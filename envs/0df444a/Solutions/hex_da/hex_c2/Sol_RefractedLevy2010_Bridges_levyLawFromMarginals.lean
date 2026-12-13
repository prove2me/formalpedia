-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyLawFromMarginals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:32:09.644247+00:00
-- url     : https://prove2.me/submissions/3128df37-d8ec-4d8b-86e0-601b6fc54c51

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology BigOperators
noncomputable section

universe u v

theorem solution {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hmX : ∀ t,Measurable (X t)) (hmY : ∀ t,Measurable (Y t))
    (hMarg : ∀ t,P.map (X t)=Q.map (Y t)) :
    IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q := by
  classical
  have hXm : Measurable (fun ω t => X t ω) := measurable_pi_lambda _ hmX
  have hYm : Measurable (fun ω t => Y t ω) := measurable_pi_lambda _ hmY
  refine ⟨hXm.aemeasurable,hYm.aemeasurable,?_⟩
  let F (I : Finset ℝ≥0) : Measure (I → ℝ) := P.map (fun ω i => X i ω)
  haveI (I : Finset ℝ≥0) : IsProbabilityMeasure (F I) :=
    Measure.isProbabilityMeasure_map (measurable_pi_lambda _ fun i : I => hmX i).aemeasurable
  have hXp : IsProjectiveLimit (P.map (fun ω t => X t ω)) F := by
    intro I
    rw [Measure.map_map (show Measurable (I.restrict : (ℝ≥0 → ℝ) → I → ℝ) from
      measurable_pi_lambda _ fun i : I => measurable_pi_apply i.val) hXm]
    rfl
  refine hXp.unique ?_
  intro I
  rw [Measure.map_map (show Measurable (I.restrict : (ℝ≥0 → ℝ) → I → ℝ) from
    measurable_pi_lambda _ fun i : I => measurable_pi_apply i.val) hYm]
  change Q.map (fun ω (i : I) => Y i ω) = P.map (fun ω (i : I) => X i ω)
  let k := I.card
  let e := I.orderIsoOfFin (rfl : I.card=k)
  let τ : Fin (k+1) → ℝ≥0 := Fin.cons 0 (fun j => (e j).val)
  have hτ : Monotone τ := by
    intro i j hij
    refine Fin.cases (fun _ => bot_le) (fun i hi => ?_) i hij
    refine Fin.cases (fun h => ?_) (fun j h => ?_) j hi
    · change i.val+1 ≤ 0 at h
      omega
    · exact e.monotone (show i≤j from by
        change i.val+1 ≤ j.val+1 at h
        change i.val ≤ j.val
        omega)
  let DX (i : Fin k) := increment X (τ i.castSucc) (τ i.succ)
  let DY (i : Fin k) := increment Y (τ i.castSucc) (τ i.succ)
  have hD (i : Fin k) : P.map (DX i)=Q.map (DY i) := by
    have H : τ i.castSucc+(τ i.succ-τ i.castSucc)=τ i.succ :=
      add_tsub_cancel_of_le (hτ (Fin.castSucc_le_succ i))
    have HX := (hX.stationary_increments (τ i.castSucc) (τ i.succ-τ i.castSucc)).map_eq
    have HY := (hY.stationary_increments (τ i.castSucc) (τ i.succ-τ i.castSucc)).map_eq
    rw [H] at HX HY
    have hXX : increment X 0 (τ i.succ-τ i.castSucc)=X (τ i.succ-τ i.castSucc) := by
      funext ω
      simp [increment,hX.start_zero]
    have hYY : increment Y 0 (τ i.succ-τ i.castSucc)=Y (τ i.succ-τ i.castSucc) := by
      funext ω
      simp [increment,hY.start_zero]
    rw [hXX] at HX
    rw [hYY] at HY
    exact HX.trans ((hMarg _).trans HY.symm)
  have hDx (i : Fin k) : AEMeasurable (DX i) P :=
    ((hmX _).sub (hmX _)).aemeasurable
  have hDy (i : Fin k) : AEMeasurable (DY i) Q :=
    ((hmY _).sub (hmY _)).aemeasurable
  have hDjoint : P.map (fun ω i => DX i ω)=Q.map (fun ω i => DY i ω) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hDx).mp (hX.indep_increments k τ hτ),
      (iIndepFun_iff_map_fun_eq_pi_map hDy).mp (hY.indep_increments k τ hτ)]
    exact congrArg Measure.pi (funext hD)
  let A (v : Fin k → ℝ) (i : I) :=
    ∑ n ∈ Finset.range ((e.symm i).val+1), if h : n<k then v ⟨n,h⟩ else 0
  have hA : Measurable A := by
    apply measurable_pi_lambda
    intro i
    apply Finset.measurable_sum
    intro j hj
    by_cases H : j<k
    · simpa only [dif_pos H] using (measurable_pi_apply (⟨j,H⟩ : Fin k))
    · simp only [dif_neg H]; exact measurable_const
  have hPath (Z : ℝ≥0 → ℝ) (hZ : Z 0=0) :
      A (fun i => (Z (τ i.succ)-Z (τ i.castSucc))) = (fun i : I => Z i) := by
    have H (j : ℕ) (hj : j≤k) :
        (∑ n ∈ Finset.range j,
          if h : n<k then Z (τ (Fin.succ ⟨n,h⟩))-Z (τ (Fin.castSucc ⟨n,h⟩)) else 0)
        = Z (τ ⟨j,Nat.lt_succ_of_le hj⟩) := by
      induction j with
      | zero => simp [τ,hZ]
      | succ j ih =>
        have hj' : j<k := Nat.lt_of_succ_le hj
        rw [Finset.sum_range_succ,dif_pos hj',ih hj'.le]
        change Z (τ ⟨j,_⟩)+(Z (τ ⟨j+1,_⟩)-Z (τ ⟨j,_⟩))=Z (τ ⟨j+1,_⟩)
        ring
    funext i
    have H' := H ((e.symm i).val+1) (Nat.succ_le_of_lt (e.symm i).isLt)
    change A (fun i => (Z (τ i.succ)-Z (τ i.castSucc))) i=Z i
    have hr : τ ⟨(e.symm i).val+1,Nat.succ_lt_succ (e.symm i).isLt⟩ = (i:ℝ≥0) := by
      change τ (e.symm i).succ = _
      simp only [τ,Fin.cons_succ,OrderIso.apply_symm_apply]
    simpa only [A,hr] using H'
  have hCx : (A ∘ fun ω i => DX i ω)=(fun ω (i : I) => X i ω) := by
    funext ω
    exact hPath (fun t => X t ω) (congrFun hX.start_zero ω)
  have hCy : (A ∘ fun ω i => DY i ω)=(fun ω (i : I) => Y i ω) := by
    funext ω
    exact hPath (fun t => Y t ω) (congrFun hY.start_zero ω)
  have hDxM : Measurable (fun ω i => DX i ω) :=
    measurable_pi_lambda _ (fun i => (hmX _).sub (hmX _))
  have hDyM : Measurable (fun ω i => DY i ω) :=
    measurable_pi_lambda _ (fun i => (hmY _).sub (hmY _))
  calc
    _ = (Q.map (fun ω i => DY i ω)).map A := by rw [Measure.map_map hA hDyM,hCy]
    _ = (P.map (fun ω i => DX i ω)).map A := congrArg (Measure.map A) hDjoint.symm
    _ = _ := by rw [Measure.map_map hA hDxM,hCx]
