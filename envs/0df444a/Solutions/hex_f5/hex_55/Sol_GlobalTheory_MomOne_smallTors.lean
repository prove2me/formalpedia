-- Prove2me | solution 1 for GlobalTheory.MomOne.smallTors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:24:57.628751+00:00
-- url     : https://prove2.me/submissions/8b01f063-5618-4e08-b4cf-758e3f3b7cc6

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_8f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeCoordAddAndComplexMulStatement
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUniqueStatement
import Definitions.hex_04.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowers
import Theorems.hex_e5.hex_f2.Thm_P2M_GlobalTheory_MomOne_SmallTors_norm_zc__953d02924cca
import Theorems.hex_2f.hex_11.Thm_GlobalTheory_MomOne_SmallTors_norm_q_pow
import Theorems.hex_6a.hex_c0.Thm_GlobalTheory_MomOne_SmallTors_norm_eq_one
import Theorems.hex_df.hex_87.Thm_GlobalTheory_MomOne_SmallTors_norm_pow_sub_one
import Theorems.hex_ab.hex_b8.Thm_GlobalTheory_MomOne_SmallTors_eq_one_of_pow
import Theorems.hex_96.hex_18.Thm_GlobalTheory_MomOne_SmallTors_inOK_int
import Theorems.hex_3c.hex_a7.Thm_GlobalTheory_MomOne_SmallTors_inOK_of_eq
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_02.hex_36.Thm_GlobalTheory_MomOne_ShiftComp_norm_pow_sub_one
import Theorems.hex_06.hex_b4.Thm_GlobalTheory_MomOne_okArith
import Theorems.hex_6e.hex_64.Thm_GlobalTheory_T_multiplicativeCoord_add_and_complexMul
import Theorems.hex_ea.hex_70.Thm_GlobalTheory_T_smallPoint_multiplicativeCoordinate_existsUnique
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne
open SmallTors
namespace GlobalTheory.MomOne
theorem _root_.solution : ∀ (d q : ℕ) [Fact q.Prime] (M : Mdl q) (ω : ℂ_[q]), d.Prime → d % 16 = 7 → Split d q → IsOK d M.L → M.MChart ω → (∀ p p', M.Small p → M.Small p' → M.Small (p + p') ∧ M.Small (-p)) ∧ (∀ (p : ℂ) (N : ℕ), 0 < N → InOK d ((N : ℂ) * p) → M.Small p → ∃ (n : ℕ) (ζ : ℂ_[q]), ζ ^ (q ^ n) = 1 ∧ M.At ω ζ p ∧ ∀ α, InOK d α → ‖M.ι α‖ ≤ (q : ℝ) ^ (-(n : ℤ)) → InOK d (α * p)) ∧ (∀ p, PrimeTo d q p → M.Small p → InOK d p) ∧ ∀ (p α s : ℂ), InOK d α → α ≠ 0 → PrimeTo d q s → InOK d (α * p + s - 1 / 2) → M.Small p → q ≠ 2 ∧ InOK d (s - 1 / 2) := by
  intro d q hq M ω hd hd16 hsp hL hM
  obtain ⟨hadd, hcm⟩ := GlobalTheory.T.multiplicativeCoord_add_and_complexMul q M ω hM
  obtain ⟨hex, hex', huniq, hlat, h10⟩ := GlobalTheory.T.smallPoint_multiplicativeCoordinate_existsUnique q M ω hM
  obtain ⟨⟨-, -, hring⟩, halg, -, -, hhalf, -, -⟩ := okArith d q M.ι hd hd16 hsp
  have iadd : ∀ {a b}, InOK d a → InOK d b → InOK d (a + b) := fun ha hb => (hring _ _ ha hb).1
  have imul : ∀ {a b}, InOK d a → InOK d b → InOK d (a * b) := fun ha hb => (hring _ _ ha hb).2.1
  have iconj : ∀ {a}, InOK d a → InOK d (conj a) := fun ha => (hring _ _ ha ha).2.2.2
  have one_iff : ∀ p, M.At ω 1 p ↔ InOK d p := by
    intro p
    rw [hlat 1 0 p h10, zero_sub, neg_mem_iff, hL]
  have hpow : ∀ ζ p (N : ℕ), M.At ω ζ p → M.At ω (ζ ^ N) ((N : ℂ) * p) := by
    intro ζ p N h
    induction N with
    | zero => simpa using h10
    | succ N ih =>
      have := hadd _ _ _ _ ih h
      rw [pow_succ]; push_cast; rw [add_mul, one_mul]; exact this
  have htors : ∀ ζ p (N : ℕ), M.At ω ζ p → InOK d ((N : ℂ) * p) → ζ ^ N = 1 :=
    fun ζ p N h hN => huniq _ _ _ (hpow ζ p N h) ((one_iff _).2 hN)
  have h2 : ∀ (p : ℂ) (N : ℕ), 0 < N → InOK d ((N : ℂ) * p) → M.Small p → ∃ (n : ℕ) (ζ : ℂ_[q]),
      ζ ^ (q ^ n) = 1 ∧ M.At ω ζ p ∧
        ∀ α, InOK d α → ‖M.ι α‖ ≤ (q : ℝ) ^ (-(n : ℤ)) → InOK d (α * p) := by
    intro p N hN hNp hp
    obtain ⟨ζ, hζ⟩ := hex' p hp
    obtain ⟨n, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' q hq.out.ne_one
    have hm' : Nat.Coprime m q := ((Nat.Prime.coprime_iff_not_dvd hq.out).2 hm).symm
    have hz : ζ ^ (q ^ n) = 1 := by
      refine eq_one_of_pow (norm_pow_sub_one hζ.2.1 _) hm' ?_
      rw [← pow_mul]; exact htors _ _ _ hζ hNp
    refine ⟨n, ζ, hz, hζ, fun α hα hn => ?_⟩
    obtain ⟨⟨a, ha⟩, -⟩ := halg α hα
    have := hcm α a n 0 ζ p (fun l hl => (hL _).2 (imul hα ((hL _).1 hl))) ha
      (by rw [ha, norm_zc'] at hn; simpa using hn) hz hζ
    rw [pow_zero] at this
    exact (one_iff _).1 this
  refine ⟨?_, h2, ?_, ?_⟩
  · intro p p' hp hp'
    obtain ⟨ζ, hζ⟩ := hex' p hp
    obtain ⟨ζ', hζ'⟩ := hex' p' hp'
    refine ⟨(hadd _ _ _ _ hζ hζ').1, ?_⟩
    have hn : ‖ζ‖ = 1 := norm_eq_one hζ.2.1
    have h0 : ζ ≠ 0 := by rintro rfl; simp at hn
    have hinv : ‖ζ⁻¹ - 1‖ < 1 := by
      have : ζ⁻¹ - 1 = -(ζ⁻¹ * (ζ - 1)) := by field_simp; ring
      rw [this, norm_neg, norm_mul, norm_inv, hn, inv_one, one_mul]; exact hζ.2.1
    obtain ⟨r, hr⟩ := hex _ hinv
    have h3 := hadd _ _ _ _ hr hζ
    rw [inv_mul_cancel₀ h0, one_iff, ← hL] at h3
    exact ((hlat _ r (-p) hr).2 (by rwa [sub_neg_eq_add])).1
  · rintro p ⟨s, -, hsq, hsp⟩ hp
    obtain ⟨ζ, hζ⟩ := hex' p hp
    have := eq_one_of_pow hζ.2.1 hsq (htors _ _ _ hζ hsp)
    subst this
    exact (one_iff _).1 hζ
  · rintro p α s hα hα0 ⟨t, ht, htq, hts⟩ hin hp
    obtain ⟨-, ⟨N, hN⟩, -⟩ := halg α hα
    have hN0 : N ≠ 0 := by
      rintro rfl
      have : α * conj α = 0 := by simpa using hN.symm
      rcases mul_eq_zero.1 this with h | h
      · exact hα0 h
      · exact hα0 (by simpa using h)
    have h2t : InOK d (((2 * t : ℕ) : ℂ) * (s - 1 / 2)) :=
      inOK_of_eq (iadd (imul (inOK_int d 2) hts) (inOK_int d (-t))) (by push_cast; ring)
    have hNp : InOK d (((2 * t * N : ℕ) : ℂ) * p) := by
      refine inOK_of_eq (imul (iconj hα) (iadd (imul (inOK_int d (2 * t)) hin)
        (imul (inOK_int d (-1)) h2t))) ?_
      push_cast; rw [hN]; ring
    obtain ⟨n, ζ, -, -, hk⟩ := h2 p _ (by positivity) hNp hp
    have hβ : ∀ β, InOK d β → ‖M.ι β‖ ≤ (q : ℝ) ^ (-(n : ℤ)) → InOK d (β * (s - 1 / 2)) := by
      intro β hβ hn
      refine inOK_of_eq (iadd (imul hβ hin) (imul (inOK_int d (-1)) (imul hα (hk β hβ hn)))) ?_
      push_cast; ring
    have hq2 : q ≠ 2 := by
      intro h
      obtain ⟨β, hβ1, hβ2, hβ3⟩ := hhalf n
      apply hβ3
      have hodd : Odd t := by
        rw [h] at htq; exact Nat.coprime_two_right.1 htq
      obtain ⟨k, hk'⟩ := hodd
      have hk2 : (t : ℂ) = 2 * k + 1 := by exact_mod_cast hk'
      refine inOK_of_eq (iadd (iadd (imul hβ1 hts) (imul (inOK_int d (-t)) (hβ β hβ1 hβ2)))
        (imul (inOK_int d (-k)) hβ1)) ?_
      push_cast; rw [hk2]; ring
    refine ⟨hq2, ?_⟩
    have hc : Nat.Coprime (2 * t) (q ^ n) := by
      refine Nat.Coprime.pow_right n (Nat.Coprime.mul_left ?_ htq)
      exact (Nat.coprime_primes Nat.prime_two hq.out).2 hq2.symm
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hc
    have hab' : (a : ℂ) * ((2 * t : ℕ) : ℂ) + b * (q : ℂ) ^ n = 1 := by exact_mod_cast hab
    have h3 := hβ ((q : ℂ) ^ n) (inOK_of_eq (inOK_int d (q ^ n)) (by push_cast; rfl))
      (by rw [map_pow, map_natCast, norm_q_pow])
    refine inOK_of_eq (iadd (imul (inOK_int d a) h2t) (imul (inOK_int d b) h3)) ?_
    linear_combination (s - 1 / 2) * hab'
end GlobalTheory.MomOne
