-- Prove2me | solution 1 for GlobalTheory.EtaEulerProduct.hasProd_eulerInv_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:43:26.276608+00:00
-- url     : https://prove2.me/submissions/e69173a4-e493-47a3-bc19-eab383186273

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInv
import Theorems.hex_3a.hex_b4.Thm_GlobalTheory_EtaEulerProduct_inert_or_split
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
noncomputable section
namespace GlobalTheory.EtaEulerProduct
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex GlobalTheory.SelfDualLatticeCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
open scoped TensorProduct Pointwise in
open NumberField IsDedekindDomain in
private theorem absNorm_under_int_prime (K : Type) [Field K] [NumberField K] (P : Ideal (𝓞 K))
    [P.IsMaximal] : (Ideal.absNorm (P.under ℤ)).Prime := by
  haveI : (P.under ℤ).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  have hne : P.under ℤ ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int (Ideal.under ℤ P)
  have hspan := Int.ideal_span_absNorm_eq_self (P.under ℤ)
  have hprime : (Ideal.span {((Ideal.absNorm (P.under ℤ) : ℕ) : ℤ)}).IsPrime := by
    rw [hspan]; infer_instance
  have h0 : ((Ideal.absNorm (P.under ℤ) : ℕ) : ℤ) ≠ 0 := by
    intro h0; apply hne; rw [← hspan, h0, Ideal.span_singleton_eq_bot.mpr rfl]
  have := (Ideal.span_singleton_prime h0).mp hprime
  exact Int.prime_iff_natAbs_prime.mp this
open scoped TensorProduct Pointwise in
open NumberField IsDedekindDomain in
private theorem two_le_absNorm_of_isMaximal (K : Type) [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] : 2 ≤ Ideal.absNorm P := by
  have hP := Ideal.absNorm_pow_inertiaDeg (P.under ℤ) P
  have hp := absNorm_under_int_prime K P
  have hf : 0 < P.inertiaDeg ℤ := Ideal.inertiaDeg_pos P ℤ
  rw [← hP]
  calc 2 ≤ Ideal.absNorm (P.under ℤ) := hp.two_le
    _ ≤ _ := Nat.le_self_pow hf.ne' _
open scoped TensorProduct Pointwise in
open NumberField IsDedekindDomain in
private theorem abs_log_le_two_mul_abs_sub_one_of_half_le {y : ℝ} (hy : 1 / 2 ≤ y) :
    |Real.log y| ≤ 2 * |y - 1| := by
  have hy0 : 0 < y := by linarith
  rcases le_or_gt 1 y with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (by linarith)]
    linarith [Real.log_le_sub_one_of_pos hy0]
  · rw [abs_of_nonpos (Real.log_nonpos hy0.le h1.le), abs_of_neg (by linarith)]
    have := Real.one_sub_inv_le_log_of_pos hy0
    have hinv : y⁻¹ ≤ 2 := by rw [inv_le_comm₀ hy0 (by norm_num)]; linarith
    have : 1 - y⁻¹ ≥ 2 * (y - 1) := by
      have : y⁻¹ * (1 - y) ≤ 2 * (1 - y) := mul_le_mul_of_nonneg_right hinv (by linarith)
      have h' : 1 - y⁻¹ = -(y⁻¹ * (1 - y)) := by field_simp; ring
      linarith
    linarith
open scoped TensorProduct Pointwise in
open NumberField IsDedekindDomain in
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [StarRing E] in
private theorem eulerFac_hasProd_and_primesOver_card_le_two {σ : E →ₐ[F] E} (h : _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ)
    (hs : ∀ x : E, star x = σ x) (hE : _root_.Formalism.HermitianLatticesTheory.IsCMUnram E) (M : ℕ) (hM : 2 ≤ M)
    (v : HeightOneSpectrum (𝓞 F)) :
    HasProd (fun Q : v.asIdeal.primesOver (𝓞 E) => _root_.Formalism.HermitianLatticesTheory.eulerFac E M Q.1)
        (_root_.GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.eulerInv F E M v)⁻¹ ∧
      1 ≤ (v.asIdeal.primesOver (𝓞 E)).ncard ∧ (v.asIdeal.primesOver (𝓞 E)).ncard ≤ 2 ∧
      ∀ Q ∈ v.asIdeal.primesOver (𝓞 E), 0 < _root_.Formalism.HermitianLatticesTheory.eulerFac E M Q ∧
        |Real.log (_root_.Formalism.HermitianLatticesTheory.eulerFac E M Q)| ≤ 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
  haveI := v.isMaximal
  set q : ℝ := (Ideal.absNorm v.asIdeal : ℝ) with hqdef
  have hq : 2 ≤ q := by
    rw [hqdef]; exact_mod_cast two_le_absNorm_of_isMaximal F v.asIdeal
  set x : ℝ := q ^ (-(M : ℤ)) with hxdef
  have hx0 : 0 < x := zpow_pos (by linarith) _
  have hq2 : q ^ (-(2 : ℝ)) = (q ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by linarith)]; norm_cast
  have hxle : x ≤ q ^ (-(2 : ℝ)) := by
    rw [hq2, hxdef, zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hM)
  have hq4 : (q ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hx4 : x ≤ 1 / 4 := by linarith
  rcases _root_.GlobalTheory.EtaEulerProduct.inert_or_split h hs hE v with ⟨hF, hn, hQ⟩ | ⟨hF, hn, hQ⟩
  · set t : ℝ := (-1) ^ M * x with htdef
    have habs : |t| = x := by
      rw [htdef, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hx0]
    have ht : |t| ≤ 1 / 4 := habs ▸ hx4
    have hval : ∀ Q ∈ v.asIdeal.primesOver (𝓞 E), _root_.Formalism.HermitianLatticesTheory.eulerFac E M Q = (1 - t)⁻¹ := by
      intro Q hQm
      unfold _root_.Formalism.HermitianLatticesTheory.eulerFac
      rw [if_pos (hQ Q hQm).1, (hQ Q hQm).2]
      push_cast
      rw [Real.sqrt_sq (by positivity)]
    have heul : _root_.GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.eulerInv F E M v = 1 - t := by
      unfold _root_.GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.eulerInv _root_.GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.etaV _root_.GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.resCard
      rw [if_pos hF]
    have hpos : 0 < 1 - t := by linarith [le_abs_self t]
    refine ⟨?_, by omega, by omega, fun Q hQm => ⟨by rw [hval Q hQm]; positivity, ?_⟩⟩
    · obtain ⟨Q₀, hQ₀⟩ := Set.ncard_eq_one.mp hn
      have hQ₀m : Q₀ ∈ v.asIdeal.primesOver (𝓞 E) := hQ₀ ▸ Set.mem_singleton Q₀
      rw [heul, ← hval Q₀ hQ₀m]
      rw [hQ₀, ← Finset.coe_singleton]
      convert Finset.hasProd ({Q₀} : Finset (Ideal (𝓞 E))) (fun Q => _root_.Formalism.HermitianLatticesTheory.eulerFac E M Q) using 1
      all_goals first | rfl | rw [Finset.prod_singleton]
    · rw [hval Q hQm, Real.log_inv, abs_neg]
      have := abs_log_le_two_mul_abs_sub_one_of_half_le (y := 1 - t) (by linarith [le_abs_self t])
      have h1 : |1 - t - 1| = |t| := by rw [sub_sub_cancel_left, abs_neg]
      rw [h1, habs] at this
      linarith
  · have hval : ∀ Q ∈ v.asIdeal.primesOver (𝓞 E), _root_.Formalism.HermitianLatticesTheory.eulerFac E M Q = (1 - x) ^ (-1 / 2 : ℝ) := by
      intro Q hQm
      unfold _root_.Formalism.HermitianLatticesTheory.eulerFac
      rw [if_neg (hQ Q hQm).1, (hQ Q hQm).2]
    have heul : _root_.GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.eulerInv F E M v = 1 - x := by
      unfold _root_.GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.eulerInv _root_.GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.etaV _root_.GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.resCard
      rw [if_neg hF]; simp [hxdef, hqdef]
    have hpos : 0 < 1 - x := by linarith
    refine ⟨?_, by omega, by omega, fun Q hQm => ⟨by rw [hval Q hQm]; positivity, ?_⟩⟩
    · obtain ⟨Q₁, Q₂, hne, hS⟩ := Set.ncard_eq_two.mp hn
      have hQ₁ : Q₁ ∈ v.asIdeal.primesOver (𝓞 E) := hS ▸ Set.mem_insert _ _
      have hQ₂ : Q₂ ∈ v.asIdeal.primesOver (𝓞 E) := hS ▸ Set.mem_insert_of_mem _ rfl
      have hprod : _root_.Formalism.HermitianLatticesTheory.eulerFac E M Q₁ * _root_.Formalism.HermitianLatticesTheory.eulerFac E M Q₂ = (1 - x)⁻¹ := by
        rw [hval Q₁ hQ₁, hval Q₂ hQ₂, ← Real.rpow_add hpos]
        norm_num
        exact Real.rpow_neg_one _
      rw [heul, ← hprod, hS, ← Finset.coe_pair]
      convert Finset.hasProd ({Q₁, Q₂} : Finset (Ideal (𝓞 E))) (fun Q => _root_.Formalism.HermitianLatticesTheory.eulerFac E M Q) using 1
      all_goals first | rfl | rw [Finset.prod_pair hne]
    · rw [hval Q hQm, Real.log_rpow hpos, abs_mul]
      have := abs_log_le_two_mul_abs_sub_one_of_half_le (y := 1 - x) (by linarith)
      have h1 : |1 - x - 1| = x := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hx0]
      rw [h1] at this
      have h2 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [h2]
      linarith
open scoped TensorProduct Pointwise in
open NumberField IsDedekindDomain in
private theorem under_int_eq_of_absNorm_eq (K : Type) [Field K] [NumberField K]
    (P Q : Ideal (𝓞 K)) [P.IsMaximal] [Q.IsMaximal] (h : Ideal.absNorm P = Ideal.absNorm Q) :
    P.under ℤ = Q.under ℤ := by
  have hP := Ideal.absNorm_pow_inertiaDeg (P.under ℤ) P
  have hQ := Ideal.absNorm_pow_inertiaDeg (Q.under ℤ) Q
  have hPp := absNorm_under_int_prime K P
  have hQp := absNorm_under_int_prime K Q
  have hfP : 0 < P.inertiaDeg ℤ := Ideal.inertiaDeg_pos P ℤ
  have hfQ : 0 < Q.inertiaDeg ℤ := Ideal.inertiaDeg_pos Q ℤ
  have heq : Ideal.absNorm (P.under ℤ) = Ideal.absNorm (Q.under ℤ) := by
    have h1 := hPp.pow_minFac hfP.ne'
    have h2 := hQp.pow_minFac hfQ.ne'
    rw [← h1, ← h2, hP, hQ, h]
  rw [← Int.ideal_span_absNorm_eq_self (P.under ℤ), ← Int.ideal_span_absNorm_eq_self (Q.under ℤ),
    heq]
open scoped TensorProduct Pointwise in
open NumberField IsDedekindDomain in
private theorem summable_absNorm_maximal_rpow_neg (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} => (Ideal.absNorm P.1 : ℝ) ^ (-s)) := by
  set d := Module.finrank ℚ K
  have hfib : ∀ n : ℕ, ∀ t : Finset {P : Ideal (𝓞 K) // P.IsMaximal},
      (∀ P ∈ t, Ideal.absNorm P.1 = n) → t.card ≤ d := by
    intro n t ht
    rcases t.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
    · simp
    haveI := P₀.2
    haveI : (P₀.1.under ℤ).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P₀.1
    have hne : P₀.1.under ℤ ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int (Ideal.under ℤ P₀.1)
    calc t.card = (t.map (Function.Embedding.subtype _)).card := (Finset.card_map _).symm
      _ ≤ (IsDedekindDomain.primesOverFinset (P₀.1.under ℤ) (𝓞 K)).card := by
        apply Finset.card_le_card
        intro Q hQ
        obtain ⟨Q, hQt, rfl⟩ := Finset.mem_map.mp hQ
        haveI := Q.2
        have hlies : Q.1.LiesOver (P₀.1.under ℤ) := ⟨?_⟩
        · exact (IsDedekindDomain.mem_primesOverFinset_iff hne (𝓞 K)).mpr ⟨Q.2.isPrime, hlies⟩
        exact (under_int_eq_of_absNorm_eq K Q.1 P₀.1 ((ht Q hQt).trans (ht P₀ hP₀).symm)).symm
      _ ≤ d := Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K hne
  let e : {P : Ideal (𝓞 K) // P.IsMaximal} ≃
      Σ n : ℕ, {P : {P : Ideal (𝓞 K) // P.IsMaximal} // Ideal.absNorm P.1 = n} :=
    (Equiv.sigmaFiberEquiv (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} => Ideal.absNorm P.1)).symm
  have hfin : ∀ n : ℕ, Finite {P : {P : Ideal (𝓞 K) // P.IsMaximal} // Ideal.absNorm P.1 = n} := by
    intro n
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq
      {P : {P : Ideal (𝓞 K) // P.IsMaximal} // Ideal.absNorm P.1 = n} (d + 1)
    have := hfib n (t.map (Function.Embedding.subtype _)) (by
      intro P hP
      obtain ⟨P, -, rfl⟩ := Finset.mem_map.mp hP
      exact P.2)
    rw [Finset.card_map, ht] at this
    omega
  rw [← e.symm.summable_iff]
  refine (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr ⟨fun n => by haveI := hfin n; exact Summable.of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun n => ?_) ((Real.summable_nat_rpow.mpr (by linarith : -s < -1)).mul_left (d : ℝ))
  haveI := hfin n
  letI := Fintype.ofFinite {P : {P : Ideal (𝓞 K) // P.IsMaximal} // Ideal.absNorm P.1 = n}
  have hconst : ∀ y : {P : {P : Ideal (𝓞 K) // P.IsMaximal} // Ideal.absNorm P.1 = n},
      (Ideal.absNorm y.1.1 : ℝ) ^ (-s) = (n : ℝ) ^ (-s) := fun y => by rw [y.2]
  simp only [e, Equiv.symm_symm, Equiv.sigmaFiberEquiv_apply]
  rw [tsum_congr hconst, tsum_const, nsmul_eq_mul]
  gcongr
  have hc := hfib n (Finset.univ.map (Function.Embedding.subtype
      (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} => Ideal.absNorm P.1 = n))) (by
    intro P hP
    obtain ⟨P, -, rfl⟩ := Finset.mem_map.mp hP
    exact P.2)
  rw [Finset.card_map, Finset.card_univ] at hc
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hc
end GlobalTheory.EtaEulerProduct
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaEulerProduct
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex GlobalTheory.SelfDualLatticeCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [StarRing E]
namespace GlobalTheory.EtaEulerProduct
namespace _root_.GlobalTheory.EtaEulerProduct
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [StarRing E] (σ : E →ₐ[F] E), _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ →
    (∀ x : E, star x = σ x) → _root_.Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ M : ℕ, 2 ≤ M →
    0 < _root_.Formalism.HermitianLatticesTheory.lValEta E M ∧
      HasProd (fun v => (_root_.GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex.eulerInv F E M v)⁻¹) (_root_.Formalism.HermitianLatticesTheory.lValEta E M) := by
  intro F E _ _ _ _ _ _ σ h hs hE M hM
  set g : {P : Ideal (𝓞 E) // P.IsMaximal} → ℝ := fun P => _root_.Formalism.HermitianLatticesTheory.eulerFac E M P.1 with hg
  let e := Equiv.sigmaFiberEquiv
    (fun P : {P : Ideal (𝓞 E) // P.IsMaximal} => _root_.GlobalTheory.EtaEulerProduct.below F P)
  have hmem : ∀ P : {P : Ideal (𝓞 E) // P.IsMaximal},
      P.1 ∈ (_root_.GlobalTheory.EtaEulerProduct.below F P).asIdeal.primesOver (𝓞 E) := fun P =>
    (_root_.GlobalTheory.EtaEulerProduct.fibreEquiv (_root_.GlobalTheory.EtaEulerProduct.below F P) ⟨P, rfl⟩).2
  have hfib := fun v => eulerFac_hasProd_and_primesOver_card_le_two h hs hE M hM v
  have hgpos : ∀ P, 0 < g P := fun P => ((hfib _).2.2.2 P.1 (hmem P)).1
  have hfin : ∀ v : HeightOneSpectrum (𝓞 F),
      Finite {P : {P : Ideal (𝓞 E) // P.IsMaximal} // _root_.GlobalTheory.EtaEulerProduct.below F P = v} := by
    intro v
    haveI : Finite (v.asIdeal.primesOver (𝓞 E)) :=
      Set.finite_coe_iff.mpr (Set.finite_of_ncard_ne_zero (by have := (hfib v).2.1; omega))
    exact Finite.of_equiv _ (_root_.GlobalTheory.EtaEulerProduct.fibreEquiv v).symm
  have hsumF : Summable (fun v : HeightOneSpectrum (𝓞 F) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) := by
    have hinj : Function.Injective (fun v : HeightOneSpectrum (𝓞 F) =>
        (⟨v.asIdeal, v.isMaximal⟩ : {P : Ideal (𝓞 F) // P.IsMaximal})) := by
      intro v w hvw
      exact HeightOneSpectrum.ext (congrArg Subtype.val hvw)
    have h2 := summable_absNorm_maximal_rpow_neg F (s := 2) (by norm_num)
    have h3 := h2.comp_injective hinj
    exact h3
  have hsum : Summable (fun P => Real.log (g P)) := by
    apply Summable.of_abs
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun v => ?_, ?_⟩
    · haveI := hfin v
      exact Summable.of_finite
    · refine Summable.of_nonneg_of_le (fun v => tsum_nonneg fun _ => abs_nonneg _) (fun v => ?_)
        (hsumF.mul_left 4)
      haveI := hfin v
      letI := Fintype.ofFinite
        {P : {P : Ideal (𝓞 E) // P.IsMaximal} // _root_.GlobalTheory.EtaEulerProduct.below F P = v}
      rw [tsum_fintype]
      have hb : ∀ y : {P : {P : Ideal (𝓞 E) // P.IsMaximal} // _root_.GlobalTheory.EtaEulerProduct.below F P = v},
          |Real.log (g y.1)| ≤ 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
        intro y
        have hm := hmem y.1
        rw [y.2] at hm
        exact ((hfib v).2.2.2 y.1.1 hm).2
      have hcard : (Fintype.card {P : {P : Ideal (𝓞 E) // P.IsMaximal} //
          _root_.GlobalTheory.EtaEulerProduct.below F P = v} : ℝ) ≤ 2 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_congr (_root_.GlobalTheory.EtaEulerProduct.fibreEquiv v),
          Nat.card_coe_set_eq]
        exact_mod_cast (hfib v).2.2.1
      calc ∑ y, |Real.log (g (e ⟨v, y⟩))|
          ≤ ∑ _y : {P : {P : Ideal (𝓞 E) // P.IsMaximal} // _root_.GlobalTheory.EtaEulerProduct.below F P = v},
            2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) :=
            Finset.sum_le_sum fun y _ => hb y
        _ = Fintype.card {P : {P : Ideal (𝓞 E) // P.IsMaximal} //
              _root_.GlobalTheory.EtaEulerProduct.below F P = v} *
            (2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ 2 * (2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) := by
            gcongr
        _ = 4 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by ring
  obtain ⟨S, hS⟩ := hsum
  have hprod : HasProd g (Real.exp S) := by
    first
    | exact Real.hasProd_of_hasSum_log hgpos hS
    | exact hasProd_of_hasSum_log (fun P => (hgpos P).ne') hS
  have hval : _root_.Formalism.HermitianLatticesTheory.lValEta E M = Real.exp S := by
    unfold _root_.Formalism.HermitianLatticesTheory.lValEta
    exact hprod.tprod_eq
  refine ⟨by rw [hval]; exact Real.exp_pos S, ?_⟩
  rw [hval]
  have hsig : HasProd (g ∘ e) (Real.exp S) := (e.hasProd_iff).mpr hprod
  refine hsig.sigma (fun v => ?_)
  have := (hfib v).1
  rw [← (_root_.GlobalTheory.EtaEulerProduct.fibreEquiv v).hasProd_iff] at this
  exact this
end _root_.GlobalTheory.EtaEulerProduct
end GlobalTheory.EtaEulerProduct
