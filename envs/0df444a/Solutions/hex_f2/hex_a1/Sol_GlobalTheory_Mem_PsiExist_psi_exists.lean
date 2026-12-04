-- Prove2me | solution 1 for GlobalTheory.Mem.PsiExist.psi_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:53:42.291534+00:00
-- url     : https://prove2.me/submissions/eec8f519-a395-4b77-b091-761b576846a2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitsCOfModEqOne
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_8f.hex_50.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsPrimitiveRootTorsionOrder
import Definitions.hex_8d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsResidueCharPow
import Theorems.hex_31.hex_bb.Thm_GlobalTheory_Mem_PsiExist_exists_exponent
import Theorems.hex_7c.hex_bf.Thm_GlobalTheory_Mem_PsiExist_loc_eq_one
import Theorems.hex_45.hex_f4.Thm_GlobalTheory_Mem_PsiExist_loc_pow
import Theorems.hex_9c.hex_3e.Thm_GlobalTheory_Mem_PsiExist_trivOn_pow
import Theorems.hex_36.hex_e6.Thm_GlobalTheory_Mem_PsiExist_not_mem_of_coprime
import Theorems.hex_39.hex_89.Thm_GlobalTheory_Mem_PsiExist_finite_over
import Theorems.hex_80.hex_ac.Thm_GlobalTheory_Mem_PsiExist_exists_basic
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_64.hex_b4.Thm_Formalism_HC_HostRaw_w_pos
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_9e.hex_26.Thm_GlobalTheory_Mem_Chr_splitsC_main
import Theorems.hex_bc.hex_ac.Thm_GlobalTheory_Mem_Chr_splitsC_of_modEq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PsiExist
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
open Classical
namespace GlobalTheory.Mem.PsiExist
theorem _root_.solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (l : ℕ), l.Prime → ∀ T : Finset ℕ, 0 ∉ T → ∃ (Q : Finset (HeightOneSpectrum (𝓞 H.E))) (ψ : HChar H.E), Q.Nonempty ∧ IsPsi (H := H) l Q ψ ∧ SplitsCompletely (H := H) Q ∧ ∀ v ∈ Q, ∀ p ∈ T, ¬ OverP H p v := by
  intro R H l hl T hT
  have hN : H.w * l * (H.QS * H.q * H.d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero H.w_pos.ne' hl.ne_zero) H.condN_ne_zero
  let P : Set ℕ := {q | q.Prime ∧ q ≡ 1 [MOD H.w * l * (H.QS * H.q * H.d)]} \ Set.Iic (l + T.sup id)
  have hP : P.Infinite := (Nat.infinite_setOfPred_prime_modEq_one hN).sdiff (Set.finite_Iic _)
  have hPp : ∀ q : P, q.1.Prime := fun q => q.2.1.1
  have hPs : ∀ q : P, SplitsC H.E q.1 := fun q =>
    GlobalTheory.Mem.Chr.splitsC_of_modEq_one R H q.1 (hPp q) (q.2.1.2.of_mul_left _)
  have hPc : ∀ (q : P) (p : ℕ), p ≠ 0 → p ≤ l + T.sup id → q.1.Coprime p := fun q p h0 hp =>
    Nat.coprime_of_lt_prime h0 (lt_of_le_of_lt hp (not_le.1 q.2.2)) (hPp q)
  choose χ ht hi htame hunr hpow w hw hord using fun q : P => exists_basic H hl.ne_zero (hPp q)
    ((Nat.modEq_iff_dvd' (hPp q).one_le).1 (q.2.1.2.of_mul_right _).symm) (hPs q)
  obtain ⟨h, hh, hexp⟩ := exists_exponent H.E
  have hlh : l * h ≠ 0 := mul_ne_zero hl.ne_zero hh.ne'
  have hχ : ∀ q, χ q ^ (l * h) = 1 := fun q => by
    rw [pow_mul]
    refine hexp _ (fun k => ?_) (hpow q)
    show (χ q).inf k ^ l = 1
    rw [hi, one_pow]
  have : NeZero (l * h) := ⟨hlh⟩
  have : Finite {v : HeightOneSpectrum (𝓞 H.E) | (l : 𝓞 H.E) ∈ v.asIdeal} := finite_over hl.ne_zero
  have : Infinite P := hP.to_subtype
  let f : P → {v : HeightOneSpectrum (𝓞 H.E) | (l : 𝓞 H.E) ∈ v.asIdeal} → rootsOfUnity (l * h) ℂ := fun q v =>
    ⟨(χ q).val v.1, congrArg (fun ξ : HChar H.E => ξ.val v.1) (hχ q)⟩
  obtain ⟨q, q', hne, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨a, m, hm, ham⟩ := Nat.exists_eq_pow_mul_and_not_dvd hlh l hl.ne_one
  have hcop : q.1.Coprime q'.1 := (Nat.coprime_primes (hPp q) (hPp q')).2 fun e => hne (Subtype.ext e)
  have hu : ∀ v, ¬ OverP H q.1 v → ¬ OverP H q'.1 v → ((χ q * (χ q')⁻¹) ^ m).UnrAt v := fun v h1 h2 x hx => by
    rw [loc_pow, (hunr q v h1).mul (hunr q' v h2).inv x hx, one_pow]
  have hov : ∀ v, ¬ ((χ q * (χ q')⁻¹) ^ m).UnrAt v → ∃ r : P, OverP H r.1 v := fun v hv => by
    by_contra hc
    exact hv (hu v (fun h => hc ⟨q, h⟩) fun h => hc ⟨q', h⟩)
  have hfin : {v | ¬ ((χ q * (χ q')⁻¹) ^ m).UnrAt v}.Finite := by
    refine ((finite_over (L := H.E) (hPp q).ne_zero).union (finite_over (hPp q').ne_zero)).subset fun v hv => ?_
    by_contra hc
    exact hv (hu v (fun h => hc (Or.inl h)) fun h => hc (Or.inr h))
  refine ⟨hfin.toFinset, (χ q * (χ q')⁻¹) ^ m, ⟨w q, hfin.mem_toFinset.2 fun hc => hm (hord q m fun x hx => ?_)⟩,
    ⟨⟨a, ?_⟩, trivOn_pow ((ht q).mul (ht q').inv) m, fun v x hx hx' => ?_, fun v => ?_, fun v hv x => ?_, fun v hv => ?_⟩,
    fun v hv p hp hpv v' hv' => ?_, fun v hv p hp => ?_⟩
  · have h1 := hc x hx
    rwa [loc_pow, HChar.loc_mul, HChar.loc_inv, hunr q' _ (not_mem_of_coprime hcop (hw q)) x hx, inv_one, mul_one] at h1
  · unfold HChar.OrderDvd
    rw [← pow_mul, mul_comm m, ← ham, mul_pow, inv_pow, hχ, hχ, inv_one, mul_one]
  · rw [loc_pow, (htame q v).mul (htame q' v).inv x hx hx', one_pow]
  · rw [hfin.mem_toFinset]
    exact not_not.symm
  · have h1 : ∀ r : P, (χ r).UnrAt v := fun r => hunr r v
      (not_mem_of_coprime (hPc r l hl.ne_zero (Nat.le_add_right _ _)).symm hv)
    have h2 : (χ q).val v = (χ q').val v := congrArg Subtype.val (congrFun hf ⟨v, hv⟩)
    rw [loc_pow, loc_eq_one _ v ((h1 q).mul (h1 q').inv) (by rw [HChar.val_mul, HChar.val_inv, h2, mul_inv_cancel]),
      one_pow]
  · obtain ⟨r, hr⟩ := hov v (hfin.mem_toFinset.1 hv)
    exact (GlobalTheory.Mem.Chr.splitsC_main R H r.1 (hPp r) (hPs r) v hr).2.2.1
  · obtain ⟨r, hr⟩ := hov v (hfin.mem_toFinset.1 hv)
    have e : r.1 = p := by
      by_contra e
      exact not_mem_of_coprime ((Nat.coprime_primes (hPp r) hp).2 e) hr hpv
    subst e
    have h1 := GlobalTheory.Mem.Chr.splitsC_main R H r.1 (hPp r) (hPs r) v' hv'
    exact ⟨h1.1, h1.2.1⟩
  · obtain ⟨r, hr⟩ := hov v (hfin.mem_toFinset.1 hv)
    exact not_mem_of_coprime (hPc r p (fun e => hT (e ▸ hp))
      ((Finset.le_sup (f := id) hp).trans (Nat.le_add_left _ _))) hr
end GlobalTheory.Mem.PsiExist
