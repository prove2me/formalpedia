-- Prove2me | solution 1 for FourierRankQLB.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:58:57.015308+00:00
-- url     : https://prove2.me/submissions/45686499-bdcf-4b9d-bb63-178cde87b61f

import Mathlib
import Definitions.hex_db.hex_38.Def_FourierRankQLB_Wr

open MeasureTheory

namespace FourierRankQLB.Aux32

open FourierRankQLB

section ChiFacts

variable {n : ℕ}

theorem chi_mul (A B : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) : chi A Q * chi B Q = chi (A + B) Q := by
  unfold chi
  rw [← Complex.exp_add]
  congr 1
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  push_cast
  ring

theorem norm_chi (A : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) : ‖chi A Q‖ = 1 := by
  unfold chi
  rw [Complex.norm_exp]
  simp

theorem chi_zero (Q : Od n) : chi (0 : Matrix (Fin n) (Fin n) ℝ) Q = 1 := by
  unfold chi
  simp

theorem chi_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) :
    chi A Q = Complex.exp (Complex.I * ((∑ i, ∑ j, A j i * (Q : Matrix (Fin n) (Fin n) ℝ) j i : ℝ) : ℂ)) := by
  unfold chi
  congr 3

theorem measurable_chi {Y : Type} (M : Y → Matrix (Fin n) (Fin n) ℝ) [MeasurableSpace Y]
    (hM : ∀ i j, Measurable fun y => M y i j) :
    Measurable (fun p : Od n × Y => chi (M p.2) p.1) := by
  simp only [chi_eq_sum]
  apply Measurable.cexp
  apply Measurable.const_mul
  apply Measurable.complex_ofReal
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  apply Measurable.mul
  · exact (hM j i).comp measurable_snd
  · have hc : Continuous fun Q : Od n => (Q : Matrix (Fin n) (Fin n) ℝ) j i :=
      (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
    exact hc.measurable.comp measurable_fst

theorem continuous_chi_pi (Ξ : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) :
    Continuous (fun A : Fin n → Fin n → ℝ => chi (Ξ + Matrix.of A) Q) := by
  simp only [chi_eq_sum]
  apply Continuous.cexp
  apply Continuous.mul continuous_const
  apply Complex.continuous_ofReal.comp
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  apply Continuous.mul _ continuous_const
  simp only [Matrix.add_apply, Matrix.of_apply]
  fun_prop

end ChiFacts

section MulOp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem memLp_mul (c : α → ℂ) (hc : Measurable c) (h1 : ∀ a, ‖c a‖ = 1) (f : Lp K 2 μ) :
    MemLp (fun a => c a • (f : α → K) a) 2 μ :=
  MemLp.of_le (Lp.memLp f) (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun a => by rw [norm_smul, h1, one_mul])

/-- Multiplication by a unimodular measurable function. -/
noncomputable def mulL (c : α → ℂ) (hc : Measurable c) (h1 : ∀ a, ‖c a‖ = 1) :
    Lp K 2 μ →ₗᵢ[ℂ] Lp K 2 μ where
  toFun f := (memLp_mul c hc h1 f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul c hc h1 (f + g)), Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_mul c hc h1 f).toLp _) ((memLp_mul c hc h1 g).toLp _),
      MemLp.coeFn_toLp (memLp_mul c hc h1 f), MemLp.coeFn_toLp (memLp_mul c hc h1 g)]
      with a e1 e2 e3 e4 e5
    rw [e1, e3, Pi.add_apply, e4, e5, e2, Pi.add_apply, smul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul c hc h1 (z • f)), Lp.coeFn_smul z f,
      Lp.coeFn_smul z ((memLp_mul c hc h1 f).toLp _), MemLp.coeFn_toLp (memLp_mul c hc h1 f)]
      with a e1 e2 e3 e4
    rw [e1, RingHom.id_apply, e3, Pi.smul_apply, e4, e2, Pi.smul_apply, smul_comm]
  norm_map' f := by
    show ‖(memLp_mul c hc h1 f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards with a
    rw [norm_smul, h1, one_mul]

theorem mulL_coeFn (c : α → ℂ) (hc : Measurable c) (h1 : ∀ a, ‖c a‖ = 1) (f : Lp K 2 μ) :
    (mulL c hc h1 f : α → K) =ᵐ[μ] fun a => c a • (f : α → K) a :=
  MemLp.coeFn_toLp (memLp_mul c hc h1 f)

theorem mulL_mulL (c d : α → ℂ) (hc : Measurable c) (h1 : ∀ a, ‖c a‖ = 1)
    (hd : Measurable d) (h1' : ∀ a, ‖d a‖ = 1) (hcd : ∀ a, c a * d a = 1) (f : Lp K 2 μ) :
    mulL c hc h1 (mulL d hd h1' f) = f := by
  apply Lp.ext
  filter_upwards [mulL_coeFn c hc h1 (mulL d hd h1' f), mulL_coeFn d hd h1' f] with a e1 e2
  rw [e1, e2, smul_smul, hcd, one_smul]

end MulOp

section Gen

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem mrank_add_le (A B : Matrix (Fin n) (Fin n) ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have h1 : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      simp [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    rw [this]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h1).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem toLp_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*} (s : Finset ι)
    (f : ι → α → K) (hf : ∀ i, MemLp (f i) 2 μ) :
    (memLp_finset_sum' s (fun i _ => hf i)).toLp (∑ i ∈ s, f i) = ∑ i ∈ s, (hf i).toLp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.toLp_zero _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [MemLp.toLp_add (hf i) (memLp_finset_sum' s (fun j _ => hf j)), ih]

theorem memLp_snd (g : Lp K 2 ν) :
    MemLp (fun p : Od n × Y => (g : Y → K) p.2) 2 ((haarO n).prod ν) :=
  (Lp.memLp g).comp_measurePreserving measurePreserving_snd

theorem memLp_chi_smul (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j)
    (g : Lp K 2 ν) :
    MemLp (fun p : Od n × Y => chi (M p.2) p.1 • (g : Y → K) p.2) 2 ((haarO n).prod ν) :=
  MemLp.of_le (memLp_snd g) ((measurable_chi M hM).aestronglyMeasurable.smul (memLp_snd g).1)
    (Filter.Eventually.of_forall fun p => by rw [norm_smul, norm_chi, one_mul])

/-- The key approximation step: `χ_{Ξ + M(y)}(Q) g(y)` lies in `W_{r+1}` when `rank M ≤ 1`. -/
theorem gen_mem (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j)
    (hrk : ∀ᵐ y ∂ν, (M y).rank ≤ 1) (r : ℕ) (Ξ : Matrix (Fin n) (Fin n) ℝ) (hΞ : Ξ.rank ≤ r)
    (g : Lp K 2 ν) (F : Lp K 2 ((haarO n).prod ν))
    (hF : (F : Od n × Y → K) =ᵐ[(haarO n).prod ν] fun p => chi (Ξ + M p.2) p.1 • (g : Y → K) p.2) :
    F ∈ Wr n (r + 1) ν K := by
  classical
  set Mv : Y → (Fin n → Fin n → ℝ) := fun y i j => M y i j with hMv
  have hMvm : Measurable Mv := measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => hM i j))
  set s : Set (Fin n → Fin n → ℝ) := {A | (Matrix.of A).rank ≤ 1} with hs
  have h0 : (0 : Fin n → Fin n → ℝ) ∈ s := by
    simp only [hs, Set.mem_setOf_eq]
    rw [show Matrix.of (0 : Fin n → Fin n → ℝ) = 0 from rfl, Matrix.rank_zero]
    omega
  haveI : TopologicalSpace.SeparableSpace s := inferInstance
  set Mk : ℕ → SimpleFunc Y (Fin n → Fin n → ℝ) := fun k => SimpleFunc.approxOn Mv hMvm s 0 h0 k
    with hMk
  have hMkm : ∀ k i j, Measurable fun y => (Ξ + Matrix.of (Mk k y)) i j := by
    intro k i j
    simp only [Matrix.add_apply, Matrix.of_apply]
    exact measurable_const.add ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (Mk k).measurable))
  have hmemk : ∀ k, MemLp (fun p : Od n × Y => chi (Ξ + Matrix.of (Mk k p.2)) p.1 • (g : Y → K) p.2) 2 ((haarO n).prod ν) :=
    fun k => memLp_chi_smul _ (hMkm k) g
  set G : ℕ → Lp K 2 ((haarO n).prod ν) := fun k => (hmemk k).toLp _ with hG
  have hclosed : IsClosed ((Wr n (r + 1) ν K : Submodule ℂ (Lp K 2 ((haarO n).prod ν))) : Set (Lp K 2 ((haarO n).prod ν))) :=
    Submodule.isClosed_topologicalClosure _
  -- each approximant lies in `W_{r+1}`
  have hGmem : ∀ k, G k ∈ Wr n (r + 1) ν K := by
    intro k
    set R := (Mk k).range with hR
    have hpre : ∀ A, MeasurableSet ((Mk k) ⁻¹' {A}) := fun A => (Mk k).measurableSet_preimage _
    set gA : (Fin n → Fin n → ℝ) → Lp K 2 ν := fun A =>
      ((Lp.memLp g).indicator (hpre A)).toLp _ with hgA
    have hterm : ∀ A, MemLp (fun p : Od n × Y => chi (Ξ + Matrix.of A) p.1 •
        (((Mk k) ⁻¹' {A}).indicator (g : Y → K)) p.2) 2 ((haarO n).prod ν) := by
      intro A
      apply MemLp.of_le (memLp_snd g)
      · apply AEStronglyMeasurable.smul
        · exact (measurable_chi (fun _ => Ξ + Matrix.of A) (fun i j => measurable_const)).aestronglyMeasurable
        · exact (((Lp.memLp g).indicator (hpre A)).comp_measurePreserving measurePreserving_snd).1
      · filter_upwards with p
        rw [norm_smul, norm_chi, one_mul]
        by_cases hp : p.2 ∈ (Mk k) ⁻¹' {A}
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
    have hfun : (fun p : Od n × Y => chi (Ξ + Matrix.of (Mk k p.2)) p.1 • (g : Y → K) p.2) =
        ∑ A ∈ R, (fun p : Od n × Y => chi (Ξ + Matrix.of A) p.1 •
          (((Mk k) ⁻¹' {A}).indicator (g : Y → K)) p.2) := by
      funext p
      rw [Finset.sum_apply, Finset.sum_eq_single (Mk k p.2)]
      · rw [Set.indicator_of_mem (by simp)]
      · intro A _ hA
        rw [Set.indicator_of_notMem (by simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact fun h => hA h.symm), smul_zero]
      · intro h
        exact absurd ((Mk k).mem_range_self p.2) h
    have hGk : G k = ∑ A ∈ R, (hterm A).toLp _ := by
      rw [← toLp_sum R _ hterm]
      simp only [hG]
      congr 1
    rw [hGk]
    apply Submodule.sum_mem
    intro A hA
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨Ξ + Matrix.of A, gA A, ?_, ?_⟩
    · have hAs : A ∈ s := by
        obtain ⟨y, rfl⟩ := (Mk k).mem_range.mp hA
        exact SimpleFunc.approxOn_mem hMvm h0 k y
      calc (Ξ + Matrix.of A).rank ≤ Ξ.rank + (Matrix.of A).rank := mrank_add_le _ _
        _ ≤ r + 1 := Nat.add_le_add hΞ hAs
    · have h1 := MemLp.coeFn_toLp (hterm A)
      have h2 : ∀ᵐ p ∂((haarO n).prod ν), (gA A : Y → K) p.2 = (((Mk k) ⁻¹' {A}).indicator (g : Y → K)) p.2 :=
        (measurePreserving_snd.quasiMeasurePreserving).ae (MemLp.coeFn_toLp _)
      filter_upwards [h1, h2] with p e1 e2
      rw [e1, e2]
  -- convergence
  have hlim : Filter.Tendsto G Filter.atTop (nhds F) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hcongr : ∀ k, eLpNorm ((G k : Od n × Y → K) - (F : Od n × Y → K)) 2 ((haarO n).prod ν) =
        eLpNorm (fun p : Od n × Y => (chi (Ξ + Matrix.of (Mk k p.2)) p.1 - chi (Ξ + M p.2) p.1) •
          (g : Y → K) p.2) 2 ((haarO n).prod ν) := by
      intro k
      apply eLpNorm_congr_ae
      filter_upwards [MemLp.coeFn_toLp (hmemk k), hF] with p e1 e2
      simp only [Pi.sub_apply]
      rw [show (G k : Od n × Y → K) p = _ from e1, e2, sub_smul]
    simp only [hcongr]
    have hlin : Filter.Tendsto (fun k => ∫⁻ p, ‖(chi (Ξ + Matrix.of (Mk k p.2)) p.1 - chi (Ξ + M p.2) p.1) •
        (g : Y → K) p.2‖ₑ ^ (2 : ℝ) ∂((haarO n).prod ν)) Filter.atTop (nhds 0) := by
      have hbd : ∫⁻ p, (2 * ‖(g : Y → K) p.2‖ₑ) ^ (2 : ℝ) ∂((haarO n).prod ν) ≠ ⊤ := by
        have hlt := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
          (memLp_snd (n := n) g).eLpNorm_lt_top
        simp only [ENNReal.toReal_ofNat] at hlt
        have e : ∀ p : Od n × Y, (2 * ‖(g : Y → K) p.2‖ₑ) ^ (2 : ℝ) = 4 * ‖(g : Y → K) p.2‖ₑ ^ (2 : ℝ) := by
          intro p
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          congr 1
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
          norm_num
        simp only [e]
        rw [lintegral_const_mul' _ _ (by norm_num)]
        exact ENNReal.mul_ne_top (by norm_num) hlt.ne
      have h0lim : (0 : ENNReal) = ∫⁻ _p : Od n × Y, (0 : ENNReal) ∂((haarO n).prod ν) := by simp
      rw [h0lim]
      apply tendsto_lintegral_of_dominated_convergence' (fun p => (2 * ‖(g : Y → K) p.2‖ₑ) ^ (2 : ℝ))
      · intro k
        apply AEMeasurable.pow_const
        apply AEStronglyMeasurable.enorm
        apply AEStronglyMeasurable.smul
        · exact ((measurable_chi _ (hMkm k)).sub (measurable_chi _ (fun i j => measurable_const.add (hM i j)))).aestronglyMeasurable
        · exact (memLp_snd g).1
      · intro k
        filter_upwards with p
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        rw [enorm_smul]
        gcongr
        calc ‖chi (Ξ + Matrix.of (Mk k p.2)) p.1 - chi (Ξ + M p.2) p.1‖ₑ ≤
            ‖chi (Ξ + Matrix.of (Mk k p.2)) p.1‖ₑ + ‖chi (Ξ + M p.2) p.1‖ₑ := enorm_sub_le
          _ = 2 := by
            rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_chi, norm_chi]
            norm_num
      · exact hbd
      · have hae : ∀ᵐ p ∂((haarO n).prod ν), (M p.2).rank ≤ 1 :=
          (measurePreserving_snd.quasiMeasurePreserving).ae hrk
        filter_upwards [hae] with p hp
        have hmem : Mv p.2 ∈ closure s := subset_closure (show Mv p.2 ∈ s from hp)
        have ht := SimpleFunc.tendsto_approxOn hMvm h0 hmem
        have hc : Filter.Tendsto (fun k => chi (Ξ + Matrix.of (Mk k p.2)) p.1) Filter.atTop
            (nhds (chi (Ξ + M p.2) p.1)) := by
          have := ((continuous_chi_pi Ξ p.1).tendsto (Mv p.2)).comp ht
          exact this
        have hd : Filter.Tendsto (fun k => (chi (Ξ + Matrix.of (Mk k p.2)) p.1 - chi (Ξ + M p.2) p.1) •
            (g : Y → K) p.2) Filter.atTop (nhds 0) := by
          have := (hc.sub_const (chi (Ξ + M p.2) p.1)).smul_const ((g : Y → K) p.2)
          simpa using this
        have he := (continuous_enorm.tendsto (0 : K)).comp hd
        have hp2 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _ |>.comp he
        have h00 : (‖(0 : K)‖ₑ) ^ (2 : ℝ) = 0 := by simp
        rw [h00] at hp2
        exact hp2
    have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp hlin
    simp only [Function.comp_def] at this
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    refine this.congr (fun k => ?_)
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp
  exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hGmem)

end Gen

section Final

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem mul_Wr (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j)
    (hrk : ∀ᵐ y ∂ν, (M y).rank ≤ 1) (r : ℕ) (Ψ : Lp K 2 ((haarO n).prod ν))
    (hΨ : Ψ ∈ Wr n r ν K) :
    mulL (fun p : Od n × Y => chi (M p.2) p.1) (measurable_chi M hM) (fun p => norm_chi _ _) Ψ ∈
      Wr n (r + 1) ν K := by
  set L := mulL (K := K) (μ := (haarO n).prod ν) (fun p : Od n × Y => chi (M p.2) p.1)
    (measurable_chi M hM) (fun p => norm_chi _ _) with hL
  have hcomap : Wr n r ν K ≤ (Wr n (r + 1) ν K).comap L.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro f ⟨Ξ, g, hΞ, hfg⟩
      show L f ∈ Wr n (r + 1) ν K
      apply gen_mem M hM hrk r Ξ hΞ g
      filter_upwards [mulL_coeFn _ (measurable_chi M hM) (fun p => norm_chi _ _) f, hfg] with p e1 e2
      rw [e1, e2, smul_smul, chi_mul, add_comm]
    · exact (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  exact hcomap hΨ

theorem mrank_neg (A : Matrix (Fin n) (Fin n) ℝ) : (-A).rank = A.rank := by
  unfold Matrix.rank
  have h : LinearMap.range (-A).mulVecLin = LinearMap.range A.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      simp [Matrix.mulVecLin_apply, Matrix.neg_mulVec, Matrix.mulVec_neg]
    · rintro _ ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      simp [Matrix.mulVecLin_apply, Matrix.neg_mulVec, Matrix.mulVec_neg]
  rw [h]

theorem main32 {n : ℕ} {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (Γ : Y → Matrix (Fin n) (Fin n) ℝ)
    (hΓ : ∀ i j, Measurable fun y => Γ y i j) (hrank : ∀ᵐ y ∂ν, (Γ y).rank ≤ 1) :
    ∃ P : Lp K 2 ((haarO n).prod ν) ≃ₗᵢ[ℂ] Lp K 2 ((haarO n).prod ν),
      (∀ Ψ, P Ψ =ᵐ[(haarO n).prod ν] fun p => chi (Γ p.2) p.1 • Ψ p) ∧
      (∀ r, ∀ Ψ ∈ Wr n r ν K, P Ψ ∈ Wr n (r + 1) ν K) ∧
      (∀ r, ∀ Ψ ∈ Wr n r ν K, P.symm Ψ ∈ Wr n (r + 1) ν K) := by
  have hc := measurable_chi Γ hΓ
  have hΓ' : ∀ i j, Measurable fun y => (-Γ y) i j := fun i j => by
    simp only [Matrix.neg_apply]; exact (hΓ i j).neg
  have hd := measurable_chi (fun y => -Γ y) hΓ'
  have h1c : ∀ p : Od n × Y, ‖chi (Γ p.2) p.1‖ = 1 := fun p => norm_chi _ _
  have h1d : ∀ p : Od n × Y, ‖chi (-Γ p.2) p.1‖ = 1 := fun p => norm_chi _ _
  have hcd : ∀ p : Od n × Y, chi (Γ p.2) p.1 * chi (-Γ p.2) p.1 = 1 := by
    intro p; rw [chi_mul, add_neg_cancel, chi_zero]
  set L := mulL (K := K) (μ := (haarO n).prod ν) (fun p : Od n × Y => chi (Γ p.2) p.1) hc h1c with hL
  have hsurj : Function.Surjective L := fun g =>
    ⟨mulL (fun p : Od n × Y => chi (-Γ p.2) p.1) hd h1d g, mulL_mulL _ _ hc h1c hd h1d hcd g⟩
  set P := LinearIsometryEquiv.ofSurjective L hsurj with hP
  have hPapp : ∀ Ψ, P Ψ = L Ψ := fun Ψ => rfl
  have hPsymm : ∀ Ψ, P.symm Ψ = mulL (fun p : Od n × Y => chi (-Γ p.2) p.1) hd h1d Ψ := by
    intro Ψ
    rw [LinearIsometryEquiv.symm_apply_eq, hPapp]
    exact (mulL_mulL _ _ hc h1c hd h1d hcd Ψ).symm
  have hrank' : ∀ᵐ y ∂ν, (-Γ y).rank ≤ 1 := by
    filter_upwards [hrank] with y hy
    rw [mrank_neg]; exact hy
  refine ⟨P, fun Ψ => ?_, fun r Ψ hΨ => ?_, fun r Ψ hΨ => ?_⟩
  · rw [hPapp]; exact mulL_coeFn _ hc h1c Ψ
  · rw [hPapp]; exact mul_Wr Γ hΓ hrank r Ψ hΨ
  · rw [hPsymm]; exact mul_Wr (fun y => -Γ y) hΓ' hrank' r Ψ hΨ

end Final

end FourierRankQLB.Aux32

open FourierRankQLB

theorem solution {n : ℕ} {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (Γ : Y → Matrix (Fin n) (Fin n) ℝ)
    (hΓ : ∀ i j, Measurable fun y => Γ y i j) (hrank : ∀ᵐ y ∂ν, (Γ y).rank ≤ 1) :
    ∃ P : Lp K 2 ((haarO n).prod ν) ≃ₗᵢ[ℂ] Lp K 2 ((haarO n).prod ν),
      (∀ Ψ, P Ψ =ᵐ[(haarO n).prod ν] fun p => chi (Γ p.2) p.1 • Ψ p) ∧
      (∀ r, ∀ Ψ ∈ Wr n r ν K, P Ψ ∈ Wr n (r + 1) ν K) ∧
      (∀ r, ∀ Ψ ∈ Wr n r ν K, P.symm Ψ ∈ Wr n (r + 1) ν K) :=
  FourierRankQLB.Aux32.main32 ν Γ hΓ hrank
