-- Prove2me | solution 1 for ExPostPrivacy.concurrent_front
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:43:07.085904+00:00
-- url     : https://prove2.me/submissions/2a1ed701-4a1f-4170-afba-0ffe695ea096

import Theorems.hex_de.hex_b7.Thm_ExPostPrivacy_optimal_overlap_potential
import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters
import Definitions.hex_17.hex_b4.Def_ExPostPrivacy_Concurrent

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ExPostPrivacy
open scoped ENNReal NNReal ProbabilityTheory

private abbrev Local (R Y : Type) := Σ n : ℕ, Hist R Y n

private def pushHist {R Y : Type} {n : ℕ} (h : Hist R Y n) (r : R) (y : Y) : Hist R Y (n+1) :=
  Fin.snoc (α := fun _ => R × Y) h (r,y)

private def loc {k : ℕ} {R Y : Type} (i : Fin k) {n : ℕ} (h : Hist (Fin k × R) Y n) : Local R Y :=
  let js := (List.finRange n).filter (fun j => (h j).1.1 == i)
  ⟨js.length, fun j => ((h (js.get j)).1.2, (h (js.get j)).2)⟩

section
variable {X R Y : Type} {k n : ℕ}

private theorem loc_by_list {u v : Local R Y} (h : List.ofFn u.2 = List.ofFn v.2) : u = v :=
  (List.equivSigmaTuple (α := R × Y)).symm.injective h

private theorem loc_to_list (i : Fin k) (h : Hist (Fin k × R) Y n) :
    List.ofFn (loc i h).2 =
      ((List.ofFn h).filter (fun x => x.1.1 == i)).map (fun x => (x.1.2,x.2)) := by
  rw [List.ofFn_eq_map (f := h),List.filter_map,List.map_map]
  rw [← List.ofFn_getElem_eq_map]
  rfl

private theorem push_to_list (h : Hist R Y n) (r : R) (y : Y) :
    List.ofFn (pushHist h r y) = List.ofFn h ++ [(r,y)] := by
  rw [List.ofFn_succ',List.concat_eq_append]
  simp only [pushHist,Fin.snoc_castSucc,Fin.snoc_last]

private theorem loc_nil (i : Fin k) (h : Hist (Fin k × R) Y 0) :
    loc i h = ⟨0,isEmptyElim⟩ := by
  apply loc_by_list
  simp [loc_to_list]

private theorem loc_le (i : Fin k) (h : Hist (Fin k × R) Y n) : (loc i h).1 ≤ n := by
  unfold loc
  exact (List.length_filter_le _ _).trans List.length_finRange.le

private theorem loc_push (i : Fin k) (h : Hist (Fin k × R) Y n) (r : R) (y : Y) :
    loc i (pushHist h (i,r) y) = ⟨(loc i h).1 + 1, pushHist (loc i h).2 r y⟩ := by
  apply loc_by_list
  simp only [loc_to_list,push_to_list,List.filter_append]
  simp

private theorem loc_other (i j : Fin k) (hij : j ≠ i) (h : Hist (Fin k × R) Y n) (r : R) (y : Y) :
    loc j (pushHist h (i,r) y) = loc j h := by
  apply loc_by_list
  simp only [loc_to_list,push_to_list,List.filter_append]
  simp [hij.symm]

variable [MeasurableSpace R] [MeasurableSpace Y]

private theorem loc_meas (i : Fin k) (n : ℕ) :
    Measurable (fun h : Hist (Fin k × R) Y n => loc i h) := by
  let A := fun h : Hist (Fin k × R) Y n => fun j => (h j).1.1
  have ha : Measurable A := measurable_pi_lambda _ (fun j => (measurable_pi_apply j).fst.fst)
  let G := fun p : (Fin n → Fin k) × Hist (Fin k × R) Y n =>
    let js := (List.finRange n).filter (fun j => p.1 j == i)
    (⟨js.length, fun j => ((p.2 (js.get j)).1.2,(p.2 (js.get j)).2)⟩ : Local R Y)
  have hg : Measurable G := by
    apply measurable_from_prod_countable_right
    intro a
    let js := (List.finRange n).filter (fun j => a j == i)
    have hs : Measurable (Sigma.mk (β := fun n => Hist R Y n) js.length) :=
      Measurable.of_le_map (iInf_le _ _)
    have hh : Measurable (fun h : Hist (Fin k × R) Y n => fun j : Fin js.length =>
        ((h (js.get j)).1.2,(h (js.get j)).2)) :=
      measurable_pi_lambda _ fun j =>
        (measurable_pi_apply _).fst.snd.prodMk (measurable_pi_apply _).snd
    exact hs.comp hh
  exact hg.comp (ha.prodMk measurable_id)

private theorem loc_rule (P : Fin k → Process X R Y) (i : Fin k)
    (h : Hist (Fin k × R) Y n) (r : R) :
    (concurrent P).rule n (h,(i,r)) = (P i).rule (loc i h).1 ((loc i h).2,r) := rfl
end
private theorem visited_kernel {H R : Type} [MeasurableSpace H] [MeasurableSpace R]
    [StandardBorelSpace R] [Nonempty R] (m : ℕ)
    (μ : ℕ → Measure (H × R)) [∀ n, IsProbabilityMeasure (μ n)] :
    ∃ K : Kernel H R, IsMarkovKernel K ∧ ∀ n < m, ∀ S : Set (H × R), MeasurableSet S →
      (∀ h, ∀ᵐ r ∂K h, (h,r) ∈ S) → ∀ᵐ p ∂μ n, p ∈ S := by
  let ρ := ∑ n ∈ Finset.range m, μ n
  refine ⟨ρ.condKernel, inferInstance, ?_⟩
  intro n hn S hs h
  have hρ : ∀ᵐ p ∂ρ, p ∈ S := by
    have h' : ∀ᵐ p ∂(ρ.fst ⊗ₘ ρ.condKernel), p ∈ S :=
      (Measure.ae_compProd_iff hs).mpr (ae_of_all _ h)
    rwa [ρ.disintegrate ρ.condKernel] at h'
  exact (ae_finsetSum_measure_iff.mp hρ) n (Finset.mem_range.mpr hn)

private theorem hist_tag_meas {R Y : Type} [MeasurableSpace R] [MeasurableSpace Y] (j : ℕ) :
    MeasurableEmbedding (Sigma.mk (β := fun n => Hist R Y n) j) := by
  refine ⟨by intro x y h; simpa using h, Measurable.of_le_map (iInf_le _ _),?_⟩
  intro S hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((Sigma.mk n) ⁻¹' ((Sigma.mk (β := fun j => Hist R Y j) j) '' S))
  by_cases h : j = n
  · subst n
    rw [Set.preimage_image_eq _ (by intro x y h; simpa using h)]
    exact hs
  · have he : (Sigma.mk n) ⁻¹' ((Sigma.mk (β := fun j => Hist R Y j) j) '' S) = ∅ := by
      ext x
      simp [h]
    rw [he]
    exact MeasurableSet.empty

private theorem local_set_meas {R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]
    (S : (j : ℕ) → Set (Hist R Y j × R)) (hs : ∀ j, MeasurableSet (S j)) :
    MeasurableSet {p : Local R Y × R | (p.1.2,p.2) ∈ S p.1.1} := by
  let add := fun (j : ℕ) => Prod.map (Sigma.mk (β := fun n => Hist R Y n) j) (id : R → R)
  have he : {p : Local R Y × R | (p.1.2,p.2) ∈ S p.1.1} = ⋃ j, add j '' S j := by
    ext p
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨p.1.1,(p.1.2,p.2),h,rfl⟩
    · intro h
      obtain ⟨j,q,hq,rfl⟩ := Set.mem_iUnion.mp h
      exact hq
  rw [he]
  apply MeasurableSet.iUnion
  intro j
  exact ((hist_tag_meas j).prodMap MeasurableEmbedding.id).measurableSet_image' (hs j)

private theorem local_reference {k : ℕ} {R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty R] (A : RequestStrategy (Fin k × R) Y)
    (M : (n : ℕ) → Measure (Hist (Fin k × R) Y n)) [∀ n, IsProbabilityMeasure (M n)]
    (m : ℕ) (i : Fin k) :
    ∃ K : RequestStrategy R Y, ∀ S : (j : ℕ) → Set (Hist R Y j × R),
      (∀ j, MeasurableSet (S j)) → (∀ j h, ∀ᵐ r ∂K.kernel j h, (h,r) ∈ S j) →
      ∀ n < m, ∀ᵐ p ∂M n ⊗ₘ A.kernel n, ((loc i p.1).2, p.2.2) ∈ S (loc i p.1).1 := by
  let proj := fun (n : ℕ) (p : Hist (Fin k × R) Y n × (Fin k × R)) => (loc i p.1,p.2.2)
  have hm (n : ℕ) : Measurable (proj n) :=
    ((loc_meas i n).comp measurable_fst).prodMk measurable_snd.snd
  let μ := fun n => (M n ⊗ₘ A.kernel n).map (proj n)
  have : ∀ n, IsMarkovKernel (A.kernel n) := A.isMarkov
  have : ∀ n, IsProbabilityMeasure (μ n) := fun n =>
    Measure.isProbabilityMeasure_map (hm n).aemeasurable
  obtain ⟨K,hK,h⟩ := visited_kernel m μ
  let L : RequestStrategy R Y := {
    kernel := fun j => K.comap (Sigma.mk j) (hist_tag_meas j).measurable
    isMarkov := fun _ => by infer_instance
  }
  refine ⟨L,?_⟩
  intro S hs hp n hn
  have hb := h n hn _ (local_set_meas S hs) (fun p => hp p.1 p.2)
  exact (ae_map_iff (hm n).aemeasurable (local_set_meas S hs)).mp hb

noncomputable section
variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]

private theorem first_law (P : Process X R Y) (A : RequestStrategy R Y) (x : X) :
    (interLaw P A x).map (fun w => w 0) = roundKernel P A x 0 isEmptyElim := by
  let m := roundKernel P A x 0 isEmptyElim
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => R × Y)
  have hh : (interLaw P A x).map (Preorder.frestrictLe 0) = m.map e.symm := by
    unfold interLaw Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have he : e ∘ (Preorder.frestrictLe 0 : Path R Y → _) = fun w => w 0 := by
    funext w
    change w (default : Finset.Iic (0 : ℕ)).val = _
    congr 1
  rw [← he, ← Measure.map_map e.measurable (by fun_prop), hh]
  exact e.symm.map_symm_map

private def roundAvg (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) (F : Path R Y → ℝ≥0∞) (w : Path R Y) :=
  ∫⁻ z, F (Function.update w n z) ∂roundKernel P A x n (fun i => w i.val)

private theorem round_disintegrate (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) {F : Path R Y → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ w w', (∀ i, i ≤ n → w i = w' i) → F w = F w') :
    (∫⁻ w, F w ∂interLaw P A x) =
      ∫⁻ w, roundAvg P A x n F w ∂interLaw P A x := by
  let μ := interLaw P A x
  have hμ : IsProbabilityMeasure μ := by unfold μ interLaw; infer_instance
  cases n with
  | zero =>
    let G := fun z : R × Y => F (fun _ => z)
    have hG : Measurable G := hF.comp (measurable_pi_lambda _ fun _ => measurable_id)
    have hG' : F = fun w => G (w 0) := funext fun w => hdep w _ (fun i hi => by
      rw [Nat.eq_zero_of_le_zero hi])
    have hK (w : Path R Y) : roundAvg P A x 0 F w =
        ∫⁻ z, G z ∂roundKernel P A x 0 isEmptyElim := by
      unfold roundAvg
      rw [show (fun i : Fin 0 => w i.val) = (isEmptyElim : Hist R Y 0) from Subsingleton.elim _ _]
      apply lintegral_congr
      intro z
      exact hdep _ _ (fun i hi => by rw [Nat.eq_zero_of_le_zero hi, Function.update_self])
    have : IsProbabilityMeasure (interLaw P A x) := hμ
    simp_rw [hK]
    rw [lintegral_const, measure_univ, mul_one, ← first_law P A x,
       lintegral_map hG (measurable_pi_apply 0), hG']
  | succ n =>
    let H := Finset.Iic n → R × Y
    let pre : Path R Y → H := Preorder.frestrictLe n
    have hpre : Measurable pre := measurable_pi_lambda _ fun i => measurable_pi_apply _
    let K := stepKernel P A x n
    have he : (μ.map pre) ⊗ₘ K = μ.map (fun w => (pre w, w (n+1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => R × Y) (κ := stepKernel P A x)
        (μ₀ := roundKernel P A x 0 isEmptyElim) (a := n)
    let fill := fun (p : H × (R × Y)) i => if hi : i ≤ n then
        p.1 ⟨i,Finset.mem_Iic.mpr hi⟩ else p.2
    have hf : Measurable fill := by
      apply measurable_pi_lambda
      intro i
      by_cases hi : i ≤ n
      · simp only [fill,dif_pos hi]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [fill,dif_neg hi]
        exact measurable_snd
    let G := F ∘ fill
    have hG : Measurable G := hF.comp hf
    have hval (w : Path R Y) (z : R × Y) : G (pre w,z) = F (Function.update w (n+1) z) := by
      apply hdep
      intro i hi
      by_cases hl : i ≤ n
      · simp only [fill,dif_pos hl,Function.update_of_ne (show i ≠ n+1 by omega)]
        rfl
      · have : i = n+1 := by omega
        subst i
        simp [fill]
    have hEq := Measure.lintegral_compProd (μ := μ.map pre) (κ := K) hG
    rw [he, lintegral_map hG (hpre.prodMk (measurable_pi_apply _)),
      lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := K) hG) hpre] at hEq
    simp_rw [hval,Function.update_eq_self] at hEq
    exact hEq


private def past (m : ℕ) (w : Path R Y) : Hist R Y m := fun i => w i.val

private theorem past_meas (m : ℕ) : Measurable (past (R := R) (Y := Y) m) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

private def pack (m : ℕ) (p : (Hist R Y m × R) × Y) : Hist R Y (m+1) :=
  Fin.snoc (α := fun _ => R × Y) p.1.1 (p.1.2,p.2)

private theorem pack_meas (m : ℕ) : Measurable (pack (R := R) (Y := Y) m) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [pack,Fin.snoc_last]
    exact measurable_fst.snd.prodMk measurable_snd
  · simp only [pack,Fin.snoc_castSucc]
    exact (measurable_pi_apply _).comp measurable_fst.fst

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem pack_update (m : ℕ) (w : Path R Y) (z : R × Y) :
    past (m+1) (Function.update w m z) = pack m ((past m w,z.1),z.2) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [past,pack]
  · simp [past,pack,Function.update_of_ne j.isLt.ne]

private theorem front_eq (P : Process X R Y) (A : RequestStrategy R Y) (x : X) (m : ℕ) :
    front P A (m+1) x = (front P A m x ⊗ₘ A.kernel m ⊗ₘ mechKernel P x m).map (pack m) := by
  have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
  let q := pack (R := R) (Y := Y) m ∘ MeasurableEquiv.prodAssoc.symm
  have hq : Measurable q := (pack_meas m).comp MeasurableEquiv.prodAssoc.symm.measurable
  have hm : Measurable (past (R := R) (Y := Y) m) := past_meas m
  rw [← Measure.compProd_assoc,Measure.map_map (pack_meas m) MeasurableEquiv.prodAssoc.symm.measurable]
  change (interLaw P A x).map (past (m+1)) =
    ((interLaw P A x).map (past m) ⊗ₘ roundKernel P A x m).map q
  ext1 S hS
  let F : Hist R Y (m+1) → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  have hv : ∀ w v, (∀ i, i ≤ m → w i = v i) →
      (F ∘ past (m+1)) w = (F ∘ past (m+1)) v := by
    intro w v he
    exact congrArg F (funext fun i => he i.val (Nat.le_of_lt_succ i.isLt))
  have hw (M : Measure (Hist R Y (m+1))) : M S = ∫⁻ z, F z ∂M := by
    simp [F,lintegral_indicator hS]
  rw [hw,hw,lintegral_map hF (past_meas _),lintegral_map hF hq]
  change (∫⁻ w, (F ∘ past (m+1)) w ∂interLaw P A x) =
    ∫⁻ u, (F ∘ q) u ∂(interLaw P A x).map (past m) ⊗ₘ roundKernel P A x m
  rw [round_disintegrate P A x m (hF.comp (past_meas _)) hv,
    Measure.lintegral_compProd (hF.comp hq),
    lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := roundKernel P A x m) (hF.comp hq)) hm]
  apply lintegral_congr
  intro w
  unfold roundAvg
  apply lintegral_congr
  intro z
  exact congrArg F (pack_update m w z)


private theorem front_prob (P : Process X R Y) (A : RequestStrategy R Y) (x : X) (m : ℕ) :
    IsProbabilityMeasure (front P A m x) := by
  have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
  exact Measure.isProbabilityMeasure_map (past_meas _).aemeasurable

private theorem front_nil (P : Process X R Y) (A : RequestStrategy R Y) (x : X) :
    front P A 0 x = Measure.dirac isEmptyElim := by
  have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
  unfold front
  rw [show (fun w : Path R Y => fun i : Fin 0 => w i.val) =
      fun _ => (isEmptyElim : Hist R Y 0) from funext fun _ => funext fun i => Fin.elim0 i,
    Measure.map_const, measure_univ, one_smul]

private abbrev State (R Y : Type) (n : ℕ) := Hist R Y n → ℝ≥0∞
private abbrev Score (R Y : Type) := (n : ℕ) → State R Y n

private def meanNext (P : Process X R Y) (x : X) {n : ℕ}
    (v : State R Y (n+1)) (h : Hist R Y n × R) : ℝ≥0∞ :=
  ∫⁻ y, v (pushHist h.1 h.2 y) ∂(P.rule n h).law x

private theorem mean_meas (P : Process X R Y) (x : X) {n : ℕ} {v : State R Y (n+1)}
    (hv : Measurable v) : Measurable (meanNext P x v) :=
  Measurable.lintegral_kernel_prod_right' (κ := mechKernel P x n) (hv.comp (pack_meas n))

private theorem front_step (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) {v : State R Y (n+1)} (hv : Measurable v) :
    (∫⁻ h, v h ∂front P A (n+1) x) =
      ∫⁻ p, meanNext P x v p ∂front P A n x ⊗ₘ A.kernel n := by
  have := front_prob P A x n
  have := A.isMarkov n
  rw [front_eq,lintegral_map hv (pack_meas n)]
  exact Measure.lintegral_compProd (hv.comp (pack_meas n))

private def middle (P : Process X R Y) (x y : X) : Process X R Y where
  rule n h := {
    law := fun _ => (2 : ℝ≥0∞)⁻¹ • ((P.rule n h).law x + (P.rule n h).law y)
    isProb := by
      intro _
      have := (P.rule n h).isProb x
      have := (P.rule n h).isProb y
      constructor
      rw [Measure.smul_apply,smul_eq_mul,Measure.add_apply,measure_univ,measure_univ,
        one_add_one_eq_two,ENNReal.inv_mul_cancel (by norm_num) (by finiteness)]
  }
  measurable_law := by
    intro n _
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [Measure.smul_apply,smul_eq_mul,Measure.add_apply]
    exact measurable_const.mul (((Measure.measurable_coe hS).comp (P.measurable_law n x)).add
      ((Measure.measurable_coe hS).comp (P.measurable_law n y)))

private def ratio (P : Process X R Y) (x y z : X) [StandardBorelSpace Y] (n : ℕ)
    (h : Hist R Y n × R) (u : Y) : ℝ≥0∞ :=
  ENNReal.ofReal (((mechKernel P z n).rnDeriv (mechKernel (middle P x y) x n) h u).toReal)

private theorem ratio_meas (P : Process X R Y) (x y z : X) [StandardBorelSpace Y] (n : ℕ) :
    Measurable (Function.uncurry (ratio P x y z n)) :=
  (Kernel.measurable_rnDeriv _ _).ennreal_toReal.ennreal_ofReal

private theorem ratio_density (P : Process X R Y) (x y z : X) [StandardBorelSpace Y]
    (hz : z = x ∨ z = y) (n : ℕ) (h : Hist R Y n × R) :
    (((middle P x y).rule n h).law x).withDensity (ratio P x y z n h) = (P.rule n h).law z := by
  let U := (P.rule n h).law z
  let M := ((middle P x y).rule n h).law x
  have := (P.rule n h).isProb z
  have := ((middle P x y).rule n h).isProb x
  have hM : U ≪ M := by
    intro S hS
    simp [M,middle] at hS
    rcases hz with rfl|rfl
    · exact hS.1
    · exact hS.2
  have he : ratio P x y z n h =ᵐ[M] U.rnDeriv M := by
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := mechKernel P z n)
      (η := mechKernel (middle P x y) x n) (a := h),Measure.rnDeriv_ne_top U M] with u hu h'
    change (mechKernel P z n).rnDeriv (mechKernel (middle P x y) x n) h u = U.rnDeriv M u at hu
    unfold ratio
    rw [hu,ENNReal.ofReal_toReal h']
  rw [withDensity_congr_ae he,Measure.withDensity_rnDeriv_eq U M hM]

private def probPath (P : Process X R Y) (x y z : X) [StandardBorelSpace Y] : Score R Y :=
  fun n h => ∏ i : Fin n, ratio P x y z i.val
    ((fun j => h (j.castLT (lt_trans j.isLt i.isLt))), (h i).1) (h i).2

private theorem prob_meas (P : Process X R Y) (x y z : X) [StandardBorelSpace Y] (m : ℕ) :
    Measurable (probPath P x y z m) := by
  apply Finset.measurable_fun_prod
  intro i _
  apply (ratio_meas P x y z i.val).comp
    (Measurable.prodMk (Measurable.prodMk (measurable_pi_lambda _ (fun _ => measurable_pi_apply _))
      (measurable_pi_apply i).fst) (measurable_pi_apply i).snd)

private theorem prob_fin (P : Process X R Y) (x y z : X) [StandardBorelSpace Y]
    (n : ℕ) (h : Hist R Y n) : probPath P x y z n h ≠ ⊤ := by
  unfold probPath ratio
  exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

private theorem prob_push (P : Process X R Y) (x y z : X) [StandardBorelSpace Y]
    (n : ℕ) (h : Hist R Y n) (r : R) (u : Y) :
    probPath P x y z (n+1) (pushHist h r u) =
      probPath P x y z n h * ratio P x y z n (h,r) u := by
  unfold probPath pushHist
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    congr 3
    funext j
    exact Fin.snoc_castSucc (α := fun _ => R × Y) _ _ (j.castLT (lt_trans j.isLt i.isLt))
  · simp only [Fin.snoc_last,Fin.val_last]
    have he : (fun j : Fin n => pushHist h r u j.castSucc) = h :=
      funext fun j => Fin.snoc_castSucc (α := fun _ => R × Y) _ _ _
    exact congrArg (fun v => ratio P x y z n (v,r) u) he

private theorem prob_mean (P : Process X R Y) (x y z : X) [StandardBorelSpace Y]
    (hz : z = x ∨ z = y) (n : ℕ) (h : Hist R Y n × R) :
    meanNext (middle P x y) x (probPath P x y z (n+1)) h = probPath P x y z n h.1 := by
  unfold meanNext
  simp_rw [prob_push]
  have hm : Measurable (ratio P x y z n h) := (ratio_meas P x y z n).comp
    (measurable_const.prodMk measurable_id)
  have := (P.rule n h).isProb z
  have hh := congrArg (fun M : Measure Y => M Set.univ) (ratio_density P x y z hz n h)
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] at hh
  rw [lintegral_const_mul _ hm,hh,mul_one]

private theorem front_density (P G : Process X R Y) (A : RequestStrategy R Y) (z x : X)
    (w : Score R Y) (mw : ∀ n, Measurable (w n)) (h0 : w 0 isEmptyElim = 1)
    (hw : ∀ n (h : Hist R Y n) r,
      ((G.rule n (h,r)).law x).withDensity (fun u => w (n+1) (pushHist h r u)) =
        w n h • (P.rule n (h,r)).law z)
    (m : ℕ) : (front G A m x).withDensity (w m) = front P A m z := by
  have hu (n : ℕ) (f : State R Y n) (mf : Measurable f) :
      (∫⁻ h, w n h * f h ∂front G A n x) = ∫⁻ h, f h ∂front P A n z := by
    induction n with
    | zero =>
      have hv : Measurable (fun h => w 0 h * f h) := (mw 0).mul mf
      rw [front_nil,front_nil,lintegral_dirac' _ hv,lintegral_dirac' _ mf,h0,one_mul]
    | succ n ih =>
      have mg := front_prob G A x n
      have mp := front_prob P A z n
      have mk := A.isMarkov n
      have mfw : Measurable (fun h => w (n+1) h * f h) := (mw _).mul mf
      have hstep (p : Hist R Y n × R) :
          meanNext G x (fun h => w (n+1) h * f h) p = w n p.1 * meanNext P z f p := by
        have hp := (pack_meas n).comp (measurable_const (a := p) |>.prodMk measurable_id)
        have hwp : Measurable (fun u => w (n+1) (pushHist p.1 p.2 u)) := (mw _).comp hp
        have hfp : Measurable (fun u => f (pushHist p.1 p.2 u)) := mf.comp hp
        exact (lintegral_withDensity_eq_lintegral_mul _ hwp hfp).symm.trans (by
          rw [hw,lintegral_smul_measure,smul_eq_mul]
          rfl)
      rw [front_step G A x n mfw,front_step P A z n mf,
        Measure.lintegral_compProd (mean_meas G x mfw),
        Measure.lintegral_compProd (mean_meas P z mf)]
      refine Eq.trans ?_ (ih (fun h => ∫⁻ r, meanNext P z f (h,r) ∂A.kernel n h)
        (Measurable.lintegral_kernel_prod_right' (κ := A.kernel n) (mean_meas P z mf)))
      apply lintegral_congr
      intro h
      simp_rw [hstep]
      exact lintegral_const_mul _ ((mean_meas P z mf).comp (measurable_const.prodMk measurable_id))
  ext1 S hS
  have h := hu m (S.indicator (fun _ => 1)) (measurable_const.indicator hS)
  have hs : (fun y => w m y * S.indicator (fun _ => (1 : ℝ≥0∞)) y) = S.indicator (w m) := by
    funext y
    by_cases hy : y ∈ S <;> simp [hy]
  rw [hs,lintegral_indicator hS,lintegral_indicator hS] at h
  rw [withDensity_apply _ hS]
  simpa using h

private theorem prob_density (P : Process X R Y) (A : RequestStrategy R Y)
    (x y z : X) [StandardBorelSpace Y] (hz : z = x ∨ z = y) (m : ℕ) :
    (front (middle P x y) A m x).withDensity (probPath P x y z m) = front P A m z := by
  refine front_density P (middle P x y) A z x _ (prob_meas P x y z) (by simp [probPath]) ?_ m
  intro n h r
  simp_rw [prob_push]
  have hm : Measurable (ratio P x y z n (h,r)) :=
    (ratio_meas P x y z n).comp (measurable_const.prodMk measurable_id)
  change (((middle P x y).rule n (h,r)).law x).withDensity
    (probPath P x y z n h • ratio P x y z n (h,r)) = _
  rw [withDensity_smul _ hm,ratio_density P x y z hz]

end

private theorem request_inf {H R : Type} [MeasurableSpace H] [MeasurableSpace R] [StandardBorelSpace R]
    (K : Kernel H R) [IsMarkovKernel K] (f : H × R → ℝ≥0∞) (hf : Measurable f)
    (hfin : ∀ h, f h ≠ ⊤) :
    ∃ u : H → ℝ≥0∞, Measurable u ∧ (∀ h, u h ≠ ⊤) ∧
      (∀ h, ∀ᵐ r ∂K h, u h ≤ f (h,r)) ∧
      (∀ h t, (∀ᵐ r ∂K h, t ≤ f (h,r)) → t ≤ u h) ∧
      ∀ η : ℝ≥0∞, 0 < η → ∃ L : Kernel H R, IsMarkovKernel L ∧
        ∀ h, (∫⁻ r, f (h,r) ∂L h) ≤ u h + η := by
  let u := fun h => essInf (fun r => f (h,r)) (K h)
  have hu (h : H) : ∀ᵐ r ∂K h, u h ≤ f (h,r) := ae_essInf_le
  have hub (h : H) (t : ℝ≥0∞) (ht : ∀ᵐ r ∂K h, t ≤ f (h,r)) : t ≤ u h :=
    le_essInf_of_ae_le t ht
  have hut (h : H) : u h ≠ ⊤ := by
    obtain ⟨r,hr⟩ := (hu h).exists
    exact (hr.trans_lt (lt_top_iff_ne_top.mpr (hfin _))).ne
  have hu' : Measurable u := by
    apply measurable_of_Ici
    intro t
    let S := {p | ¬ t ≤ f p}
    have hs : MeasurableSet S := (measurableSet_le measurable_const hf).compl
    have he : u ⁻¹' Set.Ici t = (fun h => K h (Prod.mk h ⁻¹' S)) ⁻¹' {0} := by
      ext h
      change t ≤ u h ↔ K h {r | ¬ t ≤ f (h,r)} = 0
      rw [← ae_iff]
      exact ⟨fun h' => (hu h).mono (fun r hr => h'.trans hr),hub h t⟩
    rw [he]
    exact Kernel.measurable_kernel_prodMk_left hs (measurableSet_singleton _)
  refine ⟨u,hu',hut,hu,hub,?_⟩
  intro η hη
  let S := {p : H × R | f p < u p.1 + η}
  let A := fun h => Prod.mk h ⁻¹' S
  let p := fun h => K h (A h)
  have hs : MeasurableSet S := measurableSet_lt hf ((hu'.comp measurable_fst).add measurable_const)
  have ha (h : H) : MeasurableSet (A h) := measurable_prodMk_left hs
  have hp : Measurable p := Kernel.measurable_kernel_prodMk_left hs
  have hp0 (h : H) : p h ≠ 0 := by
    intro h0
    apply (ENNReal.lt_add_right (hut h) hη.ne').not_ge
    apply hub
    rw [ae_iff]
    simp only [not_le]
    exact h0
  let L : Kernel H R := {
    toFun := fun h => (p h)⁻¹ • (K h).restrict (A h)
    measurable' := by
      apply Measure.measurable_of_measurable_coe
      intro s hsm
      simp only [Measure.smul_apply, Measure.restrict_apply hsm, smul_eq_mul]
      have he : (fun h => K h (s ∩ A h)) =
          (fun h => K h (Prod.mk h ⁻¹' ((Prod.snd ⁻¹' s) ∩ S))) := rfl
      exact hp.inv.mul (Kernel.measurable_kernel_prodMk_left (κ := K)
        ((measurable_snd hsm).inter hs))
  }
  have hL : IsMarkovKernel L := by
    constructor
    intro h
    constructor
    change ((p h)⁻¹ • (K h).restrict (A h)) Set.univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hp0 h) (measure_ne_top _ _)
  refine ⟨L,hL,?_⟩
  intro h
  have hmem : ∀ᵐ r ∂L h, r ∈ A h := by
    rw [ae_iff]
    change ((p h)⁻¹ • (K h).restrict (A h)) (A h)ᶜ = 0
    rw [Measure.smul_apply, Measure.restrict_apply (ha h).compl, Set.compl_inter_self,
      measure_empty,smul_zero]
  calc
    _ ≤ ∫⁻ _r, (u h + η) ∂L h := lintegral_mono_ae (hmem.mono (fun r hr => le_of_lt hr))
    _ = _ := by simp

noncomputable section
variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]

private def best (G : Process X R Y) (x : X) (K : RequestStrategy R Y)
    (p q : Score R Y) (a : ℝ≥0∞) : ℕ → Score R Y
  | 0 => fun n h => p n h ⊓ (a * q n h)
  | t+1 => fun n h =>
    essInf (fun r => meanNext G x (best G x K p q a t (n+1)) (h,r)) (K.kernel n h)

private theorem best_cap (G : Process X R Y) (x : X) (K : RequestStrategy R Y)
    (p q : Score R Y) (a : ℝ≥0∞)
    (hp : ∀ n h, meanNext G x (p (n+1)) h = p n h.1)
    (t n : ℕ) (h : Hist R Y n) : best G x K p q a t n h ≤ p n h := by
  induction t generalizing n with
  | zero => exact inf_le_left
  | succ t ih =>
    have := K.isMarkov n
    let v := best G x K p q a t (n+1)
    let f := fun r => meanNext G x v (h,r)
    have ht : ∀ᵐ r ∂K.kernel n h, essInf f (K.kernel n h) ≤ f r := ae_essInf_le
    obtain ⟨r,hr⟩ := ht.exists
    exact hr.trans ((lintegral_mono (fun z => ih (n+1) (pushHist h r z))).trans_eq (hp n (h,r)))

private theorem best_step [StandardBorelSpace R]
    (G : Process X R Y) (x : X) (K : RequestStrategy R Y)
    (p q : Score R Y) (a : ℝ≥0∞)
    (hp : ∀ n h, meanNext G x (p (n+1)) h = p n h.1)
    (hf : ∀ n h, p n h ≠ ⊤) (t n : ℕ) (hv : Measurable (best G x K p q a t (n+1))) :
    Measurable (best G x K p q a (t+1) n) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ L : Kernel (Hist R Y n) R, IsMarkovKernel L ∧
      ∀ h, (∫⁻ r, meanNext G x (best G x K p q a t (n+1)) (h,r) ∂L h) ≤
        best G x K p q a (t+1) n h + η := by
  have := K.isMarkov n
  let f := meanNext G x (best G x K p q a t (n+1))
  have hfin (h : Hist R Y n × R) : f h ≠ ⊤ := by
    exact ne_top_of_le_ne_top (hf n h.1)
      ((lintegral_mono (fun z => best_cap G x K p q a hp t (n+1)
        (pushHist h.1 h.2 z))).trans_eq (hp n h))
  obtain ⟨u,mu,_,hu,hl,hL⟩ := request_inf (K.kernel n) f (mean_meas G x hv) hfin
  have he : best G x K p q a (t+1) n = u := by
    funext h
    rw [best]
    exact le_antisymm (hl h _ ae_essInf_le) (le_essInf_of_ae_le _ (hu h))
  rw [he]
  exact ⟨mu,hL⟩

private theorem best_meas [StandardBorelSpace R]
    (G : Process X R Y) (x : X) (K : RequestStrategy R Y)
    (p q : Score R Y) (a : ℝ≥0∞)
    (hp : ∀ n h, meanNext G x (p (n+1)) h = p n h.1) (hf : ∀ n h, p n h ≠ ⊤)
    (mp : ∀ n, Measurable (p n)) (mq : ∀ n, Measurable (q n)) (t n : ℕ) :
    Measurable (best G x K p q a t n) := by
  induction t generalizing n with
  | zero => exact (mp n).inf (measurable_const.mul (mq n))
  | succ t ih => exact (best_step G x K p q a hp hf t n (ih _)).1

private theorem best_ratio
    (G : Process X R Y) (x : X) (K : RequestStrategy R Y)
    (p q : Score R Y) (a : ℝ≥0∞) (ha : 1 ≤ a) (ha' : a ≠ ⊤)
    (t n : ℕ) (h : Hist R Y n) :
    best G x K p q a t n h ≤ a * best G x K q p a t n h := by
  induction t generalizing n with
  | zero =>
    rw [best,best]
    dsimp only
    rcases le_total (q n h) (a * p n h) with hq|hq
    · rw [min_eq_left hq]
      exact inf_le_right
    rw [min_eq_right hq]
    have hl : p n h ≤ a * p n h := by simpa using mul_le_mul_left ha (p n h)
    exact inf_le_left.trans (hl.trans (mul_le_mul_right hl _))
  | succ t ih =>
    rw [best,best]
    rw [mul_comm a, ← ENNReal.div_le_iff (zero_lt_one.trans_le ha).ne' ha']
    refine le_essInf_of_ae_le _ ?_
    filter_upwards [ae_essInf_le (μ := K.kernel n h)
      (f := fun r => meanNext G x (best G x K p q a t (n+1)) (h,r))] with r hr
    rw [ENNReal.div_le_iff (zero_lt_one.trans_le ha).ne' ha',mul_comm _ a]
    refine hr.trans ?_
    unfold meanNext
    rw [← lintegral_const_mul' a _ ha']
    exact lintegral_mono (fun z => ih (n+1) (pushHist h r z))

private def valueAt (G : Process X R Y) (x : X) (K : RequestStrategy R Y)
    (p q : Score R Y) (a : ℝ≥0∞) (m : ℕ) : Score R Y :=
  fun n => best G x K p q a (m-n) n

private theorem value_step (G : Process X R Y) (x : X) (K : RequestStrategy R Y)
    (p q : Score R Y) (a : ℝ≥0∞) (m n : ℕ) (hn : n < m) :
    valueAt G x K p q a m n = best G x K p q a ((m-(n+1))+1) n := by
  unfold valueAt
  rw [show m-n = (m-(n+1))+1 by omega]

private theorem value_lower (G : Process X R Y) (x : X) (K : RequestStrategy R Y)
    (p q : Score R Y) (a : ℝ≥0∞) (m n : ℕ) (hn : n < m) (h : Hist R Y n) :
    ∀ᵐ r ∂K.kernel n h, valueAt G x K p q a m n h ≤
      meanNext G x (valueAt G x K p q a m (n+1)) (h,r) := by
  rw [value_step G x K p q a m n hn,best]
  exact ae_essInf_le

private theorem value_root [StandardBorelSpace R] (G : Process X R Y) (x : X)
    (K : RequestStrategy R Y) (p q : Score R Y) (a d : ℝ≥0∞)
    (hp : ∀ n h, meanNext G x (p (n+1)) h = p n h.1) (hf : ∀ n h, p n h ≠ ⊤)
    (mp : ∀ n, Measurable (p n)) (mq : ∀ n, Measurable (q n)) (m : ℕ)
    (ht : ∀ A : RequestStrategy R Y, d ≤ ∫⁻ h, p m h ⊓ (a * q m h) ∂front G A m x) :
    d ≤ valueAt G x K p q a m 0 isEmptyElim := by
  classical
  let v := valueAt G x K p q a m
  have mv (n : ℕ) : Measurable (v n) := best_meas G x K p q a hp hf mp mq _ _
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let η : ℝ≥0∞ := (ε : ℝ≥0∞) / ((m:ℝ≥0∞)+1)
  have hη : 0 < η := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by finiteness)
  have hchoose (n : ℕ) : ∃ L : Kernel (Hist R Y n) R, IsMarkovKernel L ∧
      ∀ h, (∫⁻ r, meanNext G x (v (n+1)) (h,r) ∂L h) ≤
        best G x K p q a ((m-(n+1))+1) n h + η :=
    (best_step G x K p q a hp hf (m-(n+1)) n (mv _)).2 η hη
  choose L hL hnear using hchoose
  let A : RequestStrategy R Y := ⟨L,hL⟩
  have hu (n : ℕ) (hn : n ≤ m) :
      (∫⁻ h, v n h ∂front G A n x) ≤ v 0 isEmptyElim + η * n := by
    induction n with
    | zero => rw [front_nil,lintegral_dirac' _ (mv 0)]; simp
    | succ n ih =>
      have := front_prob G A x n
      have := A.isMarkov n
      rw [front_step G A x n (mv _),Measure.lintegral_compProd (mean_meas G x (mv _))]
      refine le_trans (b := ∫⁻ h, v n h + η ∂front G A n x) ?_ ?_
      · apply lintegral_mono
        intro h
        have he : v n = best G x K p q a ((m-(n+1))+1) n :=
          value_step G x K p q a m n hn
        rw [he]
        exact hnear n h
      · rw [lintegral_add_left (mv n),lintegral_const,measure_univ,mul_one,
          Nat.cast_succ,mul_add,mul_one,← add_assoc]
        exact add_le_add_left (ih (by omega)) _
  have hw : v m = fun h => p m h ⊓ (a * q m h) := by simp only [v,valueAt,Nat.sub_self,best]
  have hi := hu m le_rfl
  rw [hw] at hi
  refine (ht A).trans (hi.trans (add_le_add_right ?_ _))
  refine (mul_le_mul_right (le_self_add (a := (m:ℝ≥0∞)) (b := 1)) η).trans_eq ?_
  exact ENNReal.div_mul_cancel (by positivity) (by finiteness)

end

private theorem overlap_iff {Y : Type} [MeasurableSpace Y]
    (M P Q : Measure Y) [IsProbabilityMeasure M] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (p q : Y → ℝ≥0∞) (mp : Measurable p) (mq : Measurable q)
    (hp : M.withDensity p = P) (hq : M.withDensity q = Q)
    (ε δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ S, MeasurableSet S → P S ≤ ENNReal.ofReal (Real.exp ε) * Q S + ENNReal.ofReal δ) ↔
      ENNReal.ofReal (1-δ) ≤ ∫⁻ z, p z ⊓ (ENNReal.ofReal (Real.exp ε) * q z) ∂M := by
  let c := ENNReal.ofReal (Real.exp ε)
  let r := fun z => p z ⊓ (c * q z)
  have hP {S : Set Y} (hs : MeasurableSet S) :
      (∫⁻ z in S, p z ∂M) = P S := by rw [← hp,withDensity_apply _ hs]
  have hQ {S : Set Y} (hs : MeasurableSet S) :
      (∫⁻ z in S, c*q z ∂M) = c * Q S := by
    rw [← hq,withDensity_apply _ hs,lintegral_const_mul _ mq]
  have hall {S : Set Y} (hs : MeasurableSet S) : P S + P Sᶜ = 1 :=
    (measure_add_measure_compl hs).trans (measure_univ)
  rw [ENNReal.ofReal_sub _ hδ,ENNReal.ofReal_one,tsub_le_iff_right]
  constructor
  · intro h
    let S := {z | c*q z ≤ p z}
    have hs : MeasurableSet S := measurableSet_le (measurable_const.mul mq) mp
    have he : (∫⁻ z, r z ∂M) = c * Q S + P Sᶜ := by
      rw [← lintegral_add_compl _ hs,← hQ hs,← hP hs.compl]
      congr 1
      · exact setLIntegral_congr_fun hs (fun z hz => inf_eq_right.mpr hz)
      · exact setLIntegral_congr_fun hs.compl (fun z hz => inf_eq_left.mpr (le_of_not_ge hz))
    change 1 ≤ (∫⁻ z, r z ∂M) + _
    rw [he,add_right_comm,← hall hs]
    exact add_le_add_left (h S hs) _
  · intro h S hs
    have he : (∫⁻ z, r z ∂M) ≤ c * Q S + P Sᶜ := by
      rw [← lintegral_add_compl _ hs,← hQ hs,← hP hs.compl]
      exact add_le_add (lintegral_mono (fun _ => inf_le_right))
        (lintegral_mono (fun _ => inf_le_left))
    apply ENNReal.le_of_add_le_add_right (measure_ne_top P Sᶜ)
    rw [hall hs, add_right_comm]
    exact h.trans (add_le_add_left he _)

noncomputable section
variable {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y]

private theorem local_value (P : Process X R Y) (x y : X)
    (K : RequestStrategy R Y) (m : ℕ) (ε δ : ℝ) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hh : ∀ A : RequestStrategy R Y, ∀ S, MeasurableSet S →
      front P A m x S ≤ ENNReal.ofReal (Real.exp ε) * front P A m y S + ENNReal.ofReal δ)
    (hh' : ∀ A : RequestStrategy R Y, ∀ S, MeasurableSet S →
      front P A m y S ≤ ENNReal.ofReal (Real.exp ε) * front P A m x S + ENNReal.ofReal δ) :
    let G := middle P x y
    let a := ENNReal.ofReal (Real.exp ε)
    ∃ u v : Score R Y, (∀ n, Measurable (u n)) ∧ (∀ n, Measurable (v n)) ∧
      ENNReal.ofReal (1-δ) ≤ u 0 isEmptyElim ∧ ENNReal.ofReal (1-δ) ≤ v 0 isEmptyElim ∧
      (∀ n h, u n h ≤ probPath P x y x n h ∧ v n h ≤ probPath P x y y n h ∧
        u n h ≤ a * v n h ∧ v n h ≤ a * u n h) ∧
      ∀ n < m, ∀ h, ∀ᵐ r ∂K.kernel n h, u n h ≤ meanNext G x (u (n+1)) (h,r) ∧
        v n h ≤ meanNext G x (v (n+1)) (h,r) := by
  intro G a
  let p := probPath P x y x
  let q := probPath P x y y
  have hp : ∀ n h, meanNext G x (p (n+1)) h = p n h.1 :=
    prob_mean P x y x (Or.inl rfl)
  have hq : ∀ n h, meanNext G x (q (n+1)) h = q n h.1 :=
    prob_mean P x y y (Or.inr rfl)
  have mp := prob_meas P x y x
  have mq := prob_meas P x y y
  have fp := prob_fin P x y x
  have fq := prob_fin P x y y
  have ha : 1 ≤ a := by simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr he))
  have ha' : a ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨valueAt G x K p q a m, valueAt G x K q p a m,
    fun n => best_meas G x K p q a hp fp mp mq _ _,
    fun n => best_meas G x K q p a hq fq mq mp _ _,?_,?_,?_,?_⟩
  · apply value_root G x K p q a _ hp fp mp mq
    intro A
    have := front_prob G A x m
    have := front_prob P A x m
    have := front_prob P A y m
    exact (overlap_iff _ _ _ _ _ (mp m) (mq m) (prob_density P A x y x (Or.inl rfl) m)
      (prob_density P A x y y (Or.inr rfl) m) ε δ hd).mp (hh A)
  · apply value_root G x K q p a _ hq fq mq mp
    intro A
    have := front_prob G A x m
    have := front_prob P A x m
    have := front_prob P A y m
    exact (overlap_iff _ _ _ _ _ (mq m) (mp m) (prob_density P A x y y (Or.inr rfl) m)
      (prob_density P A x y x (Or.inl rfl) m) ε δ hd).mp (hh' A)
  · exact fun n h => ⟨best_cap G x K p q a hp _ n h,best_cap G x K q p a hq _ n h,
      best_ratio G x K p q a ha ha' _ n h,best_ratio G x K q p a ha ha' _ n h⟩
  · exact fun n hn h => (value_lower G x K p q a m n hn h).and
      (value_lower G x K q p a m n hn h)

end

private theorem loc_val_meas {R Y Z : Type} {k : ℕ}
    [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace Z]
    (i : Fin k) (m : ℕ) (f : (j : ℕ) → Hist R Y j → Z) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun h : Hist (Fin k × R) Y m => f (loc i h).1 (loc i h).2) := by
  have H : Measurable (fun l : Local R Y => f l.1 l.2) := by
    intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    exact fun n => hf n hS
  exact H.comp (loc_meas i m)

private theorem global_density {X R Y : Type} {k : ℕ} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (P : Fin k → Process X R Y)
    (A : RequestStrategy (Fin k × R) Y) (x y z : X) (hz : z=x ∨ z=y) (m : ℕ) :
    let G := concurrent (fun i => middle (P i) x y)
    let w := fun h : Hist (Fin k × R) Y m => ∏ i, probPath (P i) x y z (loc i h).1 (loc i h).2
    Measurable w ∧ (front G A m x).withDensity w = front (concurrent P) A m z := by
  let G := concurrent (fun i => middle (P i) x y)
  let w := fun (n : ℕ) (h : Hist (Fin k × R) Y n) =>
    ∏ i, probPath (P i) x y z (loc i h).1 (loc i h).2
  have mw (n : ℕ) : Measurable (w n) := by
    apply Finset.measurable_fun_prod
    intro i _
    exact loc_val_meas i n _ (prob_meas (P i) x y z)
  have h0 : w 0 isEmptyElim = 1 := by
    unfold w
    apply Finset.prod_eq_one
    intro i _
    rw [loc_nil i]
    simp [probPath]
  refine ⟨mw m,front_density (concurrent P) G A z x w mw h0 ?_ m⟩
  intro n h ir
  rcases ir with ⟨i,r⟩
  let D := ratio (P i) x y z (loc i h).1 ((loc i h).2,r)
  have hm : Measurable D := (ratio_meas (P i) x y z _).comp (measurable_const.prodMk measurable_id)
  have he (u : Y) : w (n+1) (pushHist h (i,r) u) = w n h * D u := by
    let f := fun j => probPath (P j) x y z (loc j h).1 (loc j h).2
    let g := fun j => probPath (P j) x y z (loc j (pushHist h (i,r) u)).1 (loc j (pushHist h (i,r) u)).2
    have he : (∏ j ∈ Finset.univ.erase i, g j) = (∏ j ∈ Finset.univ.erase i, f j) := by
      apply Finset.prod_congr rfl
      intro j hj
      unfold g f
      rw [loc_other i j (Finset.mem_erase.mp hj).1]
    have hi : g i = f i * D u := by
      unfold g f D
      rw [loc_push i]
      exact prob_push _ _ _ _ _ _ _ _
    change (∏ j, g j) = (∏ j, f j) * D u
    rw [← Finset.prod_erase_mul _ g (Finset.mem_univ i), ← Finset.prod_erase_mul _ f (Finset.mem_univ i),
      he,hi,mul_assoc]
  simp_rw [he]
  unfold G
  rw [loc_rule,loc_rule]
  change (((middle (P i) x y).rule (loc i h).1 ((loc i h).2,r)).law x).withDensity (w n h • D) = _
  rw [withDensity_smul _ hm]
  unfold D
  rw [ratio_density (P i) x y z hz]

noncomputable section

private theorem score_push {k n : ℕ} {R Y : Type}
    (w : Fin k → Score R Y) (h : Hist (Fin k × R) Y n) (i : Fin k) (r : R) (y : Y) :
    (fun j => w j (loc j (pushHist h (i,r) y)).1 (loc j (pushHist h (i,r) y)).2) =
      Function.update (fun j => w j (loc j h).1 (loc j h).2) i
        (w i ((loc i h).1+1) (pushHist (loc i h).2 r y)) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [loc_push,Function.update_self]
  · rw [loc_other i j hj,Function.update_of_ne hj]

private theorem global_step {k : ℕ} {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]
    (G : Fin k → Process X R Y) (x : X)
    (F : (Fin k → ℝ≥0∞) → (Fin k → ℝ≥0∞) → ℝ≥0∞)
    (u v : Fin k → Score R Y) (mu : ∀ i n, Measurable (u i n)) (mv : ∀ i n, Measurable (v i n))
    (n : ℕ) (h : Hist (Fin k × R) Y n) (i : Fin k) (r : R)
    (hu : u i (loc i h).1 (loc i h).2 ≤ meanNext (G i) x (u i ((loc i h).1+1)) ((loc i h).2,r))
    (hv : v i (loc i h).1 (loc i h).2 ≤ meanNext (G i) x (v i ((loc i h).1+1)) ((loc i h).2,r))
    (a b : ℝ≥0∞)
    (ha : ∀ z : Local R Y, let s := u i z.1 z.2
                           let t := v i z.1 z.2
                           F (Function.update (fun j => u j (loc j h).1 (loc j h).2) i s)
                             (Function.update (fun j => v j (loc j h).1 (loc j h).2) i t) = a*s + b*t) :
    let W := fun (m : ℕ) (w : Hist (Fin k × R) Y m) =>
      F (fun j => u j (loc j w).1 (loc j w).2) (fun j => v j (loc j w).1 (loc j w).2)
    W n h ≤ meanNext (concurrent G) x (W (n+1)) (h,(i,r)) := by
  intro W
  let s := fun y => u i ((loc i h).1+1) (pushHist (loc i h).2 r y)
  let t := fun y => v i ((loc i h).1+1) (pushHist (loc i h).2 r y)
  let ν := ((G i).rule (loc i h).1 ((loc i h).2,r)).law x
  have hh : Measurable (pushHist (loc i h).2 r) :=
    (pack_meas (R := R) (Y := Y) (loc i h).1).comp
      (show Measurable (fun y : Y => (((loc i h).2,r),y)) by fun_prop)
  have hs : Measurable s := (mu _ _).comp hh
  have ht : Measurable t := (mv _ _).comp hh
  have h0 : W n h = a * u i (loc i h).1 (loc i h).2 + b * v i (loc i h).1 (loc i h).2 := by
    have he := ha (loc i h)
    dsimp only at he
    simp only [Function.update_eq_self] at he
    exact he
  have hnext (y : Y) : W (n+1) (pushHist h (i,r) y) = a*s y + b*t y := by
    unfold W
    rw [score_push,score_push]
    exact ha ⟨_,pushHist (loc i h).2 r y⟩
  change W n h ≤ ∫⁻ y, W (n+1) (pushHist h (i,r) y) ∂ν
  change _ ≤ ∫⁻ y, s y ∂ν at hu
  change _ ≤ ∫⁻ y, t y ∂ν at hv
  simp_rw [h0,hnext]
  rw [lintegral_add_left (show Measurable (fun y => a * s y) from measurable_const.mul hs),
    lintegral_const_mul _ hs,lintegral_const_mul _ ht]
  exact add_le_add (mul_le_mul_right hu a) (mul_le_mul_right hv b)

end

noncomputable section
variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]

private theorem prefix_telescope (G : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (W : Score R Y) (mW : ∀ n, Measurable (W n)) (m : ℕ)
    (h : ∀ n < m, ∀ᵐ p ∂front G A n x ⊗ₘ A.kernel n,
      W n p.1 ≤ meanNext G x (W (n+1)) p) :
    W 0 isEmptyElim ≤ ∫⁻ u, W m u ∂front G A m x := by
  induction m with
  | zero => rw [front_nil,lintegral_dirac' _ (mW 0)]
  | succ n ih =>
    have := front_prob G A x n
    have := A.isMarkov n
    rw [front_step G A x n (mW _)]
    refine (ih (fun j hj => h j (by omega))).trans ?_
    refine le_trans ?_ (lintegral_mono_ae (h n (Nat.lt_succ_self n)))
    rw [Measure.lintegral_compProd (f := fun p : Hist R Y n × R => W n p.1)
      ((mW n).comp measurable_fst)]
    simp

variable [StandardBorelSpace R] [StandardBorelSpace Y]

private theorem coordinates {k : ℕ} (P : Fin k → Process X R Y)
    (A : RequestStrategy (Fin k × R) Y) (x y : X) (ε δ : Fin k → ℝ)
    (he : ∀ i, 0 ≤ ε i) (hd : ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1) (m : ℕ)
    (hxy : ∀ i, ∀ B : RequestStrategy R Y, ∀ S, MeasurableSet S →
      front (P i) B m x S ≤ ENNReal.ofReal (Real.exp (ε i)) * front (P i) B m y S + ENNReal.ofReal (δ i))
    (hyx : ∀ i, ∀ B : RequestStrategy R Y, ∀ S, MeasurableSet S →
      front (P i) B m y S ≤ ENNReal.ofReal (Real.exp (ε i)) * front (P i) B m x S + ENNReal.ofReal (δ i)) :
    let G := fun i => middle (P i) x y
    let M := fun n => front (concurrent G) A n x
    ∃ u v : Fin k → Score R Y, (∀ i n, Measurable (u i n)) ∧ (∀ i n, Measurable (v i n)) ∧
      (∀ i, ENNReal.ofReal (1-δ i) ≤ u i 0 isEmptyElim) ∧
      (∀ i, ENNReal.ofReal (1-δ i) ≤ v i 0 isEmptyElim) ∧
      (∀ i j h, u i j h ≤ probPath (P i) x y x j h ∧ v i j h ≤ probPath (P i) x y y j h ∧
        u i j h ≤ ENNReal.ofReal (Real.exp (ε i)) * v i j h ∧
        v i j h ≤ ENNReal.ofReal (Real.exp (ε i)) * u i j h) ∧
      (∀ n < m, ∀ᵐ p ∂M n ⊗ₘ A.kernel n,
        let i := p.2.1
        let l := loc i p.1
        u i l.1 l.2 ≤ meanNext (G i) x (u i (l.1+1)) (l.2,p.2.2) ∧
        v i l.1 l.2 ≤ meanNext (G i) x (v i (l.1+1)) (l.2,p.2.2)) := by
  classical
  intro G M
  have hpr : ∀ n, IsProbabilityMeasure (M n) := fun n => front_prob _ _ _ _
  have hne : Nonempty R := by
    have := A.isMarkov 0
    obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure (A.kernel 0 isEmptyElim)
    exact ⟨z.2⟩
  choose K hK using fun i => local_reference A M m i
  choose u v mu mv hu hv ht hs using fun i =>
    local_value (P i) x y (K i) m (ε i) (δ i) (he i) (hd i).1 (hxy i) (hyx i)
  refine ⟨u,v,mu,mv,hu,hv,ht,?_⟩
  intro n hn
  let S := fun (i : Fin k) (j : ℕ) =>
    {p : Hist R Y j × R | j < m →
      u i j p.1 ≤ meanNext (G i) x (u i (j+1)) p ∧ v i j p.1 ≤ meanNext (G i) x (v i (j+1)) p}
  have ms (i : Fin k) (j : ℕ) : MeasurableSet (S i j) := by
    by_cases hj : j < m
    · simp only [S,hj, true_implies]
      exact (measurableSet_le ((mu i j).comp measurable_fst)
        (mean_meas (G i) x (mu i _))).inter
          (measurableSet_le ((mv i j).comp measurable_fst) (mean_meas (G i) x (mv i _)))
    · simp [S,hj]
  have ht' (i : Fin k) (j : ℕ) (h : Hist R Y j) :
      ∀ᵐ r ∂(K i).kernel j h, (h,r) ∈ S i j := by
    by_cases hj : j < m
    · filter_upwards [hs i j hj h] with r hr using fun _ => hr
    · exact ae_of_all _ (fun _ h => (hj h).elim)
  filter_upwards [ae_all_iff.mpr (fun i => hK i (S i) (ms i) (ht' i) n hn)] with p h
  exact h p.2.1 ((loc_le p.2.1 p.1).trans_lt hn)

end

theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    {k : ℕ} (hk : 0 < k) (P : Fin k → Process X R Y) (ε δ : Fin k → ℝ)
    (he : ∀ i, 0 ≤ ε i) (hd : ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (hp : ∀ i (A : RequestStrategy R Y),
      ContinualCounting.IsApproxDP (fun x y => adj x y ∨ adj y x)
        (front (P i) A m) (ε i) (δ i))
    (A : RequestStrategy (Fin k × R) Y) (E : ℝ) (hE : 0 ≤ E) :
    ContinualCounting.IsApproxDP (fun x y => adj x y ∨ adj y x)
      (front (concurrent P) A m) E (optimalDelta ε δ E) := by
  classical
  intro x y hxy
  let G := fun i => middle (P i) x y
  let M := fun n => front (concurrent G) A n x
  let U := front (concurrent P) A m x
  let V := front (concurrent P) A m y
  let p := fun h : Hist (Fin k × R) Y m =>
    ∏ i, probPath (P i) x y x (loc i h).1 (loc i h).2
  let q := fun h : Hist (Fin k × R) Y m =>
    ∏ i, probPath (P i) x y y (loc i h).1 (loc i h).2
  have hM : IsProbabilityMeasure (M m) := front_prob _ _ _ _
  have hU : IsProbabilityMeasure U := front_prob _ _ _ _
  have hV : IsProbabilityMeasure V := front_prob _ _ _ _
  obtain ⟨mp,hp'⟩ := global_density P A x y x (Or.inl rfl) m
  obtain ⟨mq,hq'⟩ := global_density P A x y y (Or.inr rfl) m
  obtain ⟨hδ,F,mF,h0,hmono,hF⟩ := optimal_overlap_potential ε δ he hd E hE
  apply (overlap_iff (M m) U V p q mp mq hp' hq' E _ hδ).mpr
  obtain ⟨u,v,mu,mv,hu,hv,ht,hs⟩ := coordinates P A x y ε δ he hd m
    (fun i B => hp i B x y hxy) (fun i B => hp i B y x hxy.symm)
  let us := fun (n : ℕ) (h : Hist (Fin k × R) Y n) (i : Fin k) =>
    u i (loc i h).1 (loc i h).2
  let vs := fun (n : ℕ) (h : Hist (Fin k × R) Y n) (i : Fin k) =>
    v i (loc i h).1 (loc i h).2
  let W := fun n h => F (us n h) (vs n h)
  have mW (n : ℕ) : Measurable (W n) := by
    have hu' : Measurable (us n) := measurable_pi_lambda _ fun i => loc_val_meas i n (u i) (mu i)
    have hv' : Measurable (vs n) := measurable_pi_lambda _ fun i => loc_val_meas i n (v i) (mv i)
    exact mF.comp (hu'.prodMk hv')
  have hadm (i : Fin k) (j : ℕ) (l : Hist R Y j) :
      u i j l ≠ ⊤ ∧ v i j l ≠ ⊤ ∧
      u i j l ≤ ENNReal.ofReal (Real.exp (ε i)) * v i j l ∧
      v i j l ≤ ENNReal.ofReal (Real.exp (ε i)) * u i j l := by
    obtain ⟨h1,h2,h3⟩ := ht i j l
    exact ⟨ne_top_of_le_ne_top (prob_fin _ _ _ _ _ _) h1,
      ne_top_of_le_ne_top (prob_fin _ _ _ _ _ _) h2,h3⟩
  have hbound : ENNReal.ofReal (1-optimalDelta ε δ E) ≤ W 0 isEmptyElim := by
    refine h0.trans (hmono _ _ (us 0 isEmptyElim) (vs 0 isEmptyElim) ?_
      (fun i => hadm i _ _) ?_ ?_)
    · intro i
      have he' : 1 ≤ ENNReal.ofReal (Real.exp (ε i)) := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (he i))
      have ha : ENNReal.ofReal (1-δ i) ≤ ENNReal.ofReal (Real.exp (ε i)) * ENNReal.ofReal (1-δ i) :=
        by simpa using mul_le_mul_left he' (ENNReal.ofReal (1-δ i))
      exact ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top,ha,ha⟩
    · intro i
      change ENNReal.ofReal (1-δ i) ≤ us 0 isEmptyElim i
      unfold us
      rw [loc_nil i]
      exact hu i
    · intro i
      change ENNReal.ofReal (1-δ i) ≤ vs 0 isEmptyElim i
      unfold vs
      rw [loc_nil i]
      exact hv i
  have htelescope : W 0 isEmptyElim ≤ ∫⁻ u, W m u ∂M m := by
    apply prefix_telescope (concurrent G) A x W mW m
    intro n hn
    filter_upwards [hs n hn] with z hz
    let i := z.2.1
    let h := z.1
    obtain ⟨a,b,ha⟩ := (hF (us n h) (vs n h) (fun j => hadm j _ _)).2 i
    refine global_step G x F u v mu mv n h i z.2.2 hz.1 hz.2 a b ?_
    intro l
    obtain ⟨h1,h2,h3,h4⟩ := hadm i l.1 l.2
    exact ha _ _ h1 h2 h3 h4
  refine (hbound.trans htelescope).trans (lintegral_mono ?_)
  intro h
  refine (hF (us m h) (vs m h) (fun i => hadm i _ _)).1.trans ?_
  exact inf_le_inf (Finset.prod_le_prod' (fun i _ => (ht i (loc i h).1 (loc i h).2).1))
    (mul_le_mul_right (Finset.prod_le_prod' (fun i _ => (ht i (loc i h).1 (loc i h).2).2.1)) _)
