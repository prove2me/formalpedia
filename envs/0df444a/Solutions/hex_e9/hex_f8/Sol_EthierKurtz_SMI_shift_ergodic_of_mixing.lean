-- Prove2me | solution 1 for EthierKurtz.SMI.shift_ergodic_of_mixing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:43:50.840677+00:00
-- url     : https://prove2.me/submissions/7b19a8e3-63b3-4df7-a30a-1d38e4e758e2

import Mathlib
import Definitions.hex_03.hex_f0.Def_EthierKurtz_stationaryLpMixing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.ShiftErgodicAux

/-- If `f` can be approximated in `L¹` by `H`-measurable integrable functions, then
`μ[f | H] = f` a.e. -/
theorem condExp_ae_eq_of_approx {Ω : Type*} (H : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Integrable f μ)
    (hH : H ≤ mΩ)
    (happrox : ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : Ω → ℝ, StronglyMeasurable[H] g ∧ Integrable g μ ∧
      eLpNorm (f - g) 1 μ < ε) :
    μ[f|H] =ᵐ[μ] f := by
  have key : ∀ ε : ℝ≥0∞, 0 < ε → eLpNorm (μ[f|H] - f) 1 μ ≤ ε + ε := by
    intro ε hε
    obtain ⟨g, hgm, hgi, hfg⟩ := happrox ε hε
    have h1 : μ[f|H] - f =ᵐ[μ] μ[f - g|H] - (f - g) := by
      have hsub := condExp_sub hf hgi H
      have hg' : μ[g|H] = g := condExp_of_stronglyMeasurable hH hgm hgi
      filter_upwards [hsub] with x hx
      simp only [Pi.sub_apply] at hx ⊢
      rw [hx, hg']
      ring
    calc eLpNorm (μ[f|H] - f) 1 μ = eLpNorm (μ[f - g|H] - (f - g)) 1 μ := eLpNorm_congr_ae h1
      _ ≤ eLpNorm (μ[f - g|H]) 1 μ + eLpNorm (f - g) 1 μ :=
          eLpNorm_sub_le integrable_condExp.aestronglyMeasurable
            (hf.sub hgi).aestronglyMeasurable le_rfl
      _ ≤ eLpNorm (f - g) 1 μ + eLpNorm (f - g) 1 μ := by
          gcongr
          exact eLpNorm_condExp_le_eLpNorm _ (refl 1)
      _ ≤ ε + ε := by gcongr <;> exact hfg.le
  have h0 : eLpNorm (μ[f|H] - f) 1 μ = 0 := by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    have hδ' : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 :=
      ENNReal.half_pos (by exact_mod_cast hδ.ne')
    have := key _ hδ'
    rw [ENNReal.add_halves] at this
    simpa using this
  have hae := (eLpNorm_eq_zero_iff
    (integrable_condExp.sub hf).aestronglyMeasurable one_ne_zero).1 h0
  filter_upwards [hae] with x hx
  simpa [sub_eq_zero] using hx

/-- Generic invariance argument: if `A` is invariant under measure-preserving maps `S n`
which carry `ℱ n` into `H`, and `ℱ` exhausts the σ-algebra, then `1_A` is a.e.
`H`-measurable. -/
theorem condExp_indicator_ae_eq {Ω : Type*} (H : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (hH : H ≤ mΩ) (ℱ : Filtration ℕ mΩ) (hℱ : ⨆ n, ℱ n = mΩ) (S : ℕ → Ω → Ω)
    (hS : ∀ n, MeasurePreserving (S n) μ μ) (hSA : ∀ n, S n ⁻¹' A = A)
    (hSm : ∀ n, Measurable[H, ℱ n] (S n)) :
    μ[A.indicator (fun _ => (1 : ℝ)) | H] =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) := by
  have hfi : Integrable (A.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hA
  apply condExp_ae_eq_of_approx H μ _ hfi hH
  intro ε hε
  have hsm : StronglyMeasurable[⨆ n, ℱ n] (A.indicator (fun _ => (1 : ℝ))) := by
    rw [hℱ]; exact (measurable_const.indicator hA).stronglyMeasurable
  have hlim := hfi.tendsto_eLpNorm_condExp (ℱ := ℱ) hsm
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨μ[A.indicator (fun _ => (1 : ℝ)) | ℱ n] ∘ S n, ?_, ?_, ?_⟩
  · exact stronglyMeasurable_condExp.comp_measurable (hSm n)
  · exact (hS n).integrable_comp_of_integrable integrable_condExp
  · have hfS : A.indicator (fun _ => (1 : ℝ)) ∘ S n = A.indicator (fun _ => (1 : ℝ)) := by
      ext x
      have : (S n x ∈ A) ↔ x ∈ A := by
        rw [← Set.mem_preimage, hSA n]
      by_cases hx : x ∈ A
      · simp [Set.indicator, hx, this.2 hx]
      · simp [Set.indicator, hx, mt this.1 hx]
    have hcomp : A.indicator (fun _ => (1 : ℝ)) - μ[A.indicator (fun _ => (1 : ℝ)) | ℱ n] ∘ S n
        = (A.indicator (fun _ => (1 : ℝ)) - μ[A.indicator (fun _ => (1 : ℝ)) | ℱ n]) ∘ S n := by
      funext x
      simp only [Pi.sub_apply, Function.comp_apply]
      rw [show A.indicator (fun _ => (1 : ℝ)) (S n x) = A.indicator (fun _ => (1 : ℝ)) x from
        congrFun hfS x]
    rw [hcomp, eLpNorm_comp_measurePreserving
      (hfi.sub integrable_condExp).aestronglyMeasurable (hS n), eLpNorm_sub_comm]
    exact hn

/-- σ-algebra of the coordinates with index `≥ m`. -/
def fut (m : ℤ) : MeasurableSpace (ℤ → ℝ) :=
  ⨆ k : {k : ℤ // m ≤ k}, MeasurableSpace.comap (fun x : ℤ → ℝ => x k.val) inferInstance

/-- σ-algebra of the coordinates with index `≤ m`. -/
def pst (m : ℤ) : MeasurableSpace (ℤ → ℝ) :=
  ⨆ k : {k : ℤ // k ≤ m}, MeasurableSpace.comap (fun x : ℤ → ℝ => x k.val) inferInstance

/-- shift by `k`. -/
def sh (k : ℤ) (x : ℤ → ℝ) : ℤ → ℝ := fun i => x (i + k)

lemma comap_le_fut {m j : ℤ} (h : m ≤ j) :
    MeasurableSpace.comap (fun x : ℤ → ℝ => x j) inferInstance ≤ fut m :=
  le_iSup_of_le (⟨j, h⟩ : {k : ℤ // m ≤ k}) le_rfl

lemma comap_le_pst {m j : ℤ} (h : j ≤ m) :
    MeasurableSpace.comap (fun x : ℤ → ℝ => x j) inferInstance ≤ pst m :=
  le_iSup_of_le (⟨j, h⟩ : {k : ℤ // k ≤ m}) le_rfl

lemma fut_le (m : ℤ) : fut m ≤ (inferInstance : MeasurableSpace (ℤ → ℝ)) :=
  iSup_le fun k => (measurable_pi_apply k.val).comap_le

lemma pst_le (m : ℤ) : pst m ≤ (inferInstance : MeasurableSpace (ℤ → ℝ)) :=
  iSup_le fun k => (measurable_pi_apply k.val).comap_le

lemma measurable_sh (k : ℤ) : Measurable (sh k) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply _

lemma measurable_sh_fut (m j k : ℤ) (h : m ≤ j + k) : Measurable[fut m, fut j] (sh k) := by
  refine Measurable.of_comap_le ?_
  simp only [fut, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun i => ?_
  exact comap_le_fut (j := i.val + k) (by have := i.2; omega)

lemma measurable_sh_pst (m j k : ℤ) (h : j + k ≤ m) : Measurable[pst m, pst j] (sh k) := by
  refine Measurable.of_comap_le ?_
  simp only [pst, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun i => ?_
  exact comap_le_pst (j := i.val + k) (by have := i.2; omega)

def futFilt : Filtration ℕ (inferInstance : MeasurableSpace (ℤ → ℝ)) where
  seq n := fut (-(n : ℤ))
  mono' a b hab := iSup_le fun k => comap_le_fut (by have := k.2; omega)
  le' n := fut_le _

def pstFilt : Filtration ℕ (inferInstance : MeasurableSpace (ℤ → ℝ)) where
  seq n := pst (n : ℤ)
  mono' a b hab := iSup_le fun k => comap_le_pst (by have := k.2; omega)
  le' n := pst_le _

lemma iSup_futFilt : ⨆ n, futFilt n = (inferInstance : MeasurableSpace (ℤ → ℝ)) := by
  refine le_antisymm (iSup_le fun n => fut_le _) ?_
  show MeasurableSpace.pi ≤ _
  refine iSup_le fun i => ?_
  exact le_trans (comap_le_fut (m := -(i.natAbs : ℤ)) (by omega)) (le_iSup (fun n => futFilt n) i.natAbs)

lemma iSup_pstFilt : ⨆ n, pstFilt n = (inferInstance : MeasurableSpace (ℤ → ℝ)) := by
  refine le_antisymm (iSup_le fun n => pst_le _) ?_
  show MeasurableSpace.pi ≤ _
  refine iSup_le fun i => ?_
  exact le_trans (comap_le_pst (m := (i.natAbs : ℤ)) (by omega)) (le_iSup (fun n => pstFilt n) i.natAbs)

lemma sh_comp (a b : ℤ) : sh a ∘ sh b = sh (a + b) := by
  funext x i
  simp only [sh, Function.comp_apply]
  congr 1
  ring

lemma sh_zero : sh 0 = id := by
  funext x i
  simp [sh]

end EthierKurtz.SMI.ShiftErgodicAux

open EthierKurtz EthierKurtz.SMI.ShiftErgodicAux

theorem solution (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ) (p : ℝ) (hp : 1 ≤ p)
    (hmix : Tendsto (fun m => stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k) p m) atTop (𝓝 0)) :
    Ergodic (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ := by
  have hT : MeasurePreserving (sh 1) μ μ := ⟨measurable_sh 1, hshift⟩
  refine ⟨hT, ⟨fun A hA hAinv => ?_⟩⟩
  change sh 1 ⁻¹' A = A at hAinv
  -- measure preservation and invariance for all shifts
  have hTm : MeasurePreserving (sh (-1)) μ μ := by
    refine ⟨measurable_sh _, ?_⟩
    conv_lhs => rw [← hT.map_eq]
    rw [Measure.map_map (measurable_sh _) (measurable_sh _), sh_comp]
    norm_num [sh_zero]
  have hAinv' : sh (-1) ⁻¹' A = A := by
    conv_lhs => rw [← hAinv]
    rw [← Set.preimage_comp, sh_comp]
    norm_num [sh_zero]
  have hmp : ∀ k, MeasurePreserving (sh k) μ μ := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [sh_zero]; exact MeasurePreserving.id μ
    | succ k ih => rw [add_comm, ← sh_comp]; exact hT.comp ih
    | pred k ih => rw [sub_eq_add_neg, add_comm, ← sh_comp]; exact hTm.comp ih
  have hinv : ∀ k, sh k ⁻¹' A = A := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [sh_zero]; rfl
    | succ k ih => rw [add_comm, ← sh_comp, Set.preimage_comp, hAinv, ih]
    | pred k ih => rw [sub_eq_add_neg, add_comm, ← sh_comp, Set.preimage_comp, hAinv', ih]
  -- 1_A is a.e. measurable w.r.t. the past and every future
  have hpast : μ[A.indicator (fun _ => (1 : ℝ)) | pst 0] =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) :=
    condExp_indicator_ae_eq (pst 0) μ A hA (pst_le 0) pstFilt iSup_pstFilt
      (fun n => sh (-(n : ℤ))) (fun n => hmp _) (fun n => hinv _)
      (fun n => measurable_sh_pst 0 n _ (by omega))
  have hfut : ∀ m : ℕ, μ[A.indicator (fun _ => (1 : ℝ)) | fut m] =ᵐ[μ]
      A.indicator (fun _ => (1 : ℝ)) := fun m =>
    condExp_indicator_ae_eq (fut m) μ A hA (fut_le m) futFilt iSup_futFilt
      (fun n => sh ((n : ℤ) + m)) (fun n => hmp _) (fun n => hinv _)
      (fun n => measurable_sh_fut m (-(n : ℤ)) _ (by omega))
  -- bound by the mixing coefficient
  have hbound : ∀ m : ℕ, eLpNorm (fun x => μ[A.indicator (fun _ => (1 : ℝ)) | pst 0] x
      - (μ A).toReal) (ENNReal.ofReal p) μ ≤ stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k) p m := by
    intro m
    let B : Set (ℤ → ℝ) := {x | μ[A.indicator (fun _ => (1 : ℝ)) | fut m] x = 1}
    have hBm : MeasurableSet[fut m] B :=
      stronglyMeasurable_condExp.measurable (measurableSet_singleton 1)
    have hAB : B =ᵐ[μ] A := by
      filter_upwards [hfut m] with x hx
      apply propext
      change μ[A.indicator (fun _ => (1 : ℝ)) | fut m] x = 1 ↔ x ∈ A
      rw [hx]
      by_cases hxA : x ∈ A <;> simp [hxA]
    have hind : B.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) :=
      indicator_ae_eq_of_ae_eq_set hAB
    have hμB : μ B = μ A := measure_congr hAB
    have heq : eLpNorm (fun x => μ[A.indicator (fun _ => (1 : ℝ)) | pst 0] x
        - (μ A).toReal) (ENNReal.ofReal p) μ = eLpNorm (fun x => μ[B.indicator (fun _ => (1 : ℝ))
        | pst 0] x - (μ B).toReal) (ENNReal.ofReal p) μ := by
      rw [hμB]
      apply eLpNorm_congr_ae
      filter_upwards [condExp_congr_ae (m := pst 0) hind] with x hx
      rw [hx]
    rw [heq]
    unfold stationaryLpMixing
    exact le_iSup_of_le (⟨B, hBm⟩ : {B' : Set (ℤ → ℝ) // MeasurableSet[fut m] B'}) le_rfl
  have hzero : eLpNorm (fun x => μ[A.indicator (fun _ => (1 : ℝ)) | pst 0] x
      - (μ A).toReal) (ENNReal.ofReal p) μ = 0 :=
    le_antisymm (ge_of_tendsto' hmix hbound) bot_le
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hae := (eLpNorm_eq_zero_iff
    ((integrable_condExp).aestronglyMeasurable.sub aestronglyMeasurable_const) hp0).1 hzero
  have hconst : ∀ᵐ x ∂μ, A.indicator (fun _ => (1 : ℝ)) x = (μ A).toReal := by
    filter_upwards [hae, hpast] with x h1 h2
    simp only [Pi.zero_apply, Pi.sub_apply] at h1
    rw [← h2]
    linarith
  rw [eventuallyConst_set]
  by_cases hc : (μ A).toReal = 1
  · left
    filter_upwards [hconst] with x hx
    by_contra hxA
    simp [hxA] at hx
    rw [← hx] at hc
    norm_num at hc
  · right
    filter_upwards [hconst] with x hx hxA
    simp [hxA] at hx
    exact hc hx.symm
