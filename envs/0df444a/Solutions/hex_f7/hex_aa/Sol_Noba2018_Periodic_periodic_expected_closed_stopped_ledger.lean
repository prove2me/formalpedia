-- Prove2me | solution 1 for Noba2018.Periodic.periodic_expected_closed_stopped_ledger
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:55:20.320553+00:00
-- url     : https://prove2.me/submissions/3f3c07f9-95be-40bf-9529-93f10f2d5ecf

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Theorems.hex_aa.hex_13.Thm_Noba2018_Periodic_right_mesh_terminal_integral_tendsto
import Theorems.hex_fa.hex_07.Thm_Noba2018_Periodic_expected_periodic_paid_mesh_closed_stop_tendsto
import Theorems.hex_06.hex_32.Thm_Noba2018_Periodic_expected_actual_stopped_source_mesh_tendsto
import Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem measurable_right_mesh_index {Ω : Type*} [MeasurableSpace Ω]
    (u : ℕ → ℝ≥0) (hu : Monotone u) (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (hCover : ∀ ω, ∃ i, θ ω ≤ u i) :
    Measurable (fun ω => rightMeshIndex u (θ ω) (hCover ω)) := by
  apply measurable_of_Iic
  intro i
  have E : (fun ω => rightMeshIndex u (θ ω) (hCover ω)) ⁻¹' Iic i = θ ⁻¹' Iic (u i) := by
    ext ω
    change rightMeshIndex u (θ ω) (hCover ω) ≤ i ↔ θ ω ≤ u i
    exact ⟨fun h => (rightMeshIndex_spec _ _ _).trans (hu h), rightMeshIndex_le _ _ _⟩
  rw [E]
  exact hθ measurableSet_Iic

private theorem periodic_discounted_three_term_grid
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x q : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω)
    (u : ℕ → ℝ≥0) (hu : u 0 = 0) (n : ℕ) :
    let E := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
    let U := fun t => reserve L x T a t ω
    let V := fun i => U (u i) + L.X (u (i+1)) ω - L.X (u i) ω
    E (u n) * f (U (u n)) = f x + ∑ i ∈ Finset.range n,
      ((E (u (i+1))*f (V i)-E (u i)*f (U (u i))) +
        E (u (i+1))*(f (U (u (i+1)))-f (V i))) := by
  dsimp only
  have hp (i : ℕ) : 0 < T i ω := (hT.2.2.1 ω).1.trans_le
    ((hT.2.2.1 ω).2.1.monotone (Nat.zero_le i))
  have hU₀ : reserve L x T a 0 ω = x := by
    simp only [reserve,riskProcess,L.X_zero,add_zero,paid,
      if_neg (not_le_of_gt (hp _)),tsum_zero,sub_zero]
  let g := fun k => Real.exp (-q*((u k : ℝ≥0) : ℝ))*f (reserve L x T a (u k) ω)
  have he (i : ℕ) :
      Real.exp (-q*((u (i+1) : ℝ≥0) : ℝ))*
          f (reserve L x T a (u i) ω+L.X (u (i+1)) ω-L.X (u i) ω) -
        Real.exp (-q*((u i : ℝ≥0) : ℝ))*f (reserve L x T a (u i) ω) +
        Real.exp (-q*((u (i+1) : ℝ≥0) : ℝ))*
          (f (reserve L x T a (u (i+1)) ω) -
            f (reserve L x T a (u i) ω+L.X (u (i+1)) ω-L.X (u i) ω)) =
        g (i+1)-g i := by
    unfold g
    ring
  simp_rw [he]
  change g n = f x + ∑ i ∈ Finset.range n, (g (i+1)-g i)
  rw [Finset.sum_range_sub]
  have hg0 : g 0 = f x := by simp [g,hu,hU₀]
  rw [hg0]
  ring

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x q : ℝ) (hq : 0 ≤ q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (ha : Adapted 𝓕 (paid T a))
    (H : ℝ≥0) (hH : 0 < H) (θ : Ω → ℝ≥0) (hθ : Measurable θ) (hθH : ∀ ω, θ ω ≤ H)
    (R : ℝ) (w G : ℝ → ℝ) (hw : Continuous w)
    (M : ℝ) (hM : ∀ z, ‖w z‖ ≤ M)
    (hG : ContinuousOn G (Icc 0 R)) (hGm : Measurable G)
    (hBand : ∀ ω s, s < θ ω → reserve L x T a s ω ∈ Icc 0 R)
    (V : ℝ≥0 → Ω → ℝ)
    (hV : ∀ ω t, 0 < t → Tendsto (reserve L x T a · ω) (𝓝[<] t) (𝓝 (V t ω)))
    (hActive : ∀ s, MeasurableSet[𝓕 s] {ω | s < θ ω})
    (hSmall : ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) R,
      |Real.exp (-q*h) * (∫ η, w (z+L.X h.toNNReal η) ∂P) -
        w z - h*G z| ≤ h*ε) :
    let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
    let U := reserve L x T a
    let Z := fun n ω => Real.exp (-q*(T n ω : ℝ)) *
      (w (available L x T a n ω-a n ω)-w (available L x T a n ω))
    (∫ ω, Real.exp (-q*(θ ω : ℝ))*w (U (θ ω) ω) ∂P) =
      w x + (∫ p : ℝ≥0×Ω,
        if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0 ∂(μ.prod P)) +
      (∫ ω, ∑ j ∈ Finset.range (count T (θ ω) ω), Z j ω ∂P) := by
  dsimp only
  letI : IsProbabilityMeasure P := L.isProbability
  obtain ⟨Δ,u,hΔ,hd,hu,hu0,hWidth,hFinal,hCover⟩ := exists_uniform_positive_horizon_mesh H hH
  let K := fun (m : ℕ) => m+1
  let k := fun m ω => rightMeshIndex (u m) (θ ω) ⟨K m,(hθH ω).trans_eq (hFinal m).symm⟩
  let U := reserve L x T a
  let E := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
  let B := fun m i ω => U (u m i) ω+(L.X (u m (i+1)) ω-L.X (u m i) ω)
  let A := fun m i ω => E (u m (i+1))*w (B m i ω)-E (u m i)*w (U (u m i) ω)
  let C := fun m i ω => E (u m (i+1))*(w (U (u m (i+1)) ω) - w (B m i ω))
  let D := fun m ω => ∑ i ∈ Finset.range (K m), if u m i < θ ω then A m i ω else 0
  let J := fun m ω => ∑ i ∈ Finset.range (K m), if u m i < θ ω then C m i ω else 0
  let terminal := fun m ω => E (u m (k m ω))*w (U (u m (k m ω)) ω)
  have hU : Adapted 𝓕 U := fun t => (measurable_const.add (L.adapted t)).sub (ha t)
  have hRight (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (U · ω) (Ici t) t := by
    have H' := paid_path_geometry T a ω
      (hT.2.2.1 ω).1 (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2
    exact (continuousWithinAt_const.add (L.rightCont ω t)).sub (H'.1 t)
  have hTmeas (m : ℕ) : AEStronglyMeasurable (terminal m) P := by
    have hk : Measurable (k m) := measurable_right_mesh_index _ (hu m).monotone θ hθ _
    have hU' (t : ℝ≥0) : Measurable (U t) := (hU t).mono (𝓕.le t) le_rfl
    have ht : Measurable (fun p : Ω×ℕ => U (u m p.2) p.1) :=
      measurable_from_prod_countable_left (fun i => by
        change Measurable (U (u m i))
        exact hU' _)
    exact (((measurable_of_countable (fun i : ℕ => E (u m i))).comp hk).mul
      (hw.measurable.comp (ht.comp (measurable_id.prodMk hk)))).aestronglyMeasurable
  have hE := right_mesh_terminal_integral_tendsto P θ U (ae_of_all _ hRight) w hw M q hM hq
    u K (fun m ω => (hθH ω).trans_eq (hFinal m).symm) hu0 Δ hΔ
    (fun m i => (hWidth m i).le) hTmeas
  have hSmall' (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m in atTop, ∀ z ∈ Icc (0 : ℝ) R,
      |Real.exp (-q*(Δ m : ℝ)) * (∫ η, w (z+L.X (Δ m) η) ∂P) -
        w z - (Δ m : ℝ)*G z| ≤ (Δ m : ℝ)*ε := by
    have hΔ' : Tendsto (fun m => (Δ m : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.continuousAt.tendsto.comp hΔ,
        Eventually.of_forall fun m => NNReal.coe_pos.2 (hd m)⟩
    filter_upwards [hΔ'.eventually (hSmall ε hε)] with m hm
    simpa only [Real.toNNReal_coe] using hm
  have hD := expected_actual_stopped_source_mesh_tendsto L H θ hθ U V hU q R hq
    G w hG hGm hw.measurable M hM hBand hV u Δ K hCover hFinal hu hu0 hWidth hΔ
    (fun m i => hActive (u m i)) hSmall'
  have hJ' := expected_periodic_paid_mesh_closed_stop_tendsto L r x q hq T hT a ha w hw M hM
    θ hθ H hθH u K hFinal hu hu0 Δ hΔ (fun m i => (hWidth m i).le)
  have hVeq (m i : ℕ) (ω : Ω) : B m i ω = x+L.X (u m (i+1)) ω-paid T a (u m i) ω := by
    unfold B U reserve riskProcess
    ring
  let Z := fun n ω => E (T n ω) *
    (w (available L x T a n ω-a n ω)-w (available L x T a n ω))
  have hJme : (∀ m, Integrable (J m) P) ∧ Tendsto (fun m => ∫ ω, J m ω ∂P) atTop
      (𝓝 (∫ ω, ∑ j ∈ Finset.range (count T (θ ω) ω), Z j ω ∂P)) := by
    simpa only [J,C,E,U,hVeq,Z] using hJ'
  have hEq (m : ℕ) : ∀ᵐ ω ∂P, terminal m ω = w x+D m ω+J m ω := by
    filter_upwards with ω
    have hh : θ ω ≤ u m (K m) := (hθH ω).trans_eq (hFinal m).symm
    rw [show D m ω = ∑ i ∈ Finset.range (k m ω), A m i ω from
      stopped_mesh_row_eq_ceiling_sum (u m) (hu m).monotone (K m) (θ ω) hh (fun i => A m i ω)]
    rw [show J m ω = ∑ i ∈ Finset.range (k m ω), C m i ω from
      stopped_mesh_row_eq_ceiling_sum (u m) (hu m).monotone (K m) (θ ω) hh (fun i => C m i ω)]
    have H' := periodic_discounted_three_term_grid L r x q T hT a w ω (u m) (hu0 m) (k m ω)
    simpa only [terminal,A,C,B,E,U,← add_sub_assoc,Finset.sum_add_distrib,add_assoc] using H'
  let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
  let D₀ := ∫ p : ℝ≥0×Ω,
    if p.1 ≤ θ p.2 then E p.1*G (V p.1 p.2) else 0 ∂(μ.prod P)
  have hDlim : Tendsto (fun m => ∫ ω, D m ω ∂P) atTop (𝓝 (∫ _ : Ω, D₀ ∂P)) := by
    simpa only [integral_const,probReal_univ,one_smul,D₀,μ,E] using hD.2
  have H' := expected_three_term_stopped_grid_limit P terminal D J _ (fun _ => D₀) _ (w x)
    hD.1 hJme.1 hEq hE hDlim hJme.2
  simpa only [integral_const,probReal_univ,one_smul,D₀,μ,E,Z,U] using H'
