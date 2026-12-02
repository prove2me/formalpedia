-- Prove2me | solution 1 for GlobalTheory.TateLimit.exists_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:44.458572+00:00
-- url     : https://prove2.me/submissions/43428aa2-b044-41e3-a56a-84f2aecf1f31

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_54.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DecompositionGroupMulEquivLocalGaloisCyclotomicStatement
import Definitions.hex_8e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionGroupCyclotomicCharacterZpowNStatement
import Definitions.hex_59.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntLengthEqOfCardQuotientEqCardSubmoduleStatement
import Definitions.hex_e6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTorsionFreeOfCardQuotientPowStatement
import Definitions.hex_77.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntModuleFiniteOfSeparatedOfFiniteQuotientAStatement
import Definitions.hex_be.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QzTorsionZmodEmbeddingStatement
import Definitions.hex_64.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoboundaryOfSubsingletonContCohomologyThreStatement
import Definitions.hex_aa.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCardStatement
import Definitions.hex_cd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContCohomologyTransportMulEquivStatement
import Definitions.hex_4a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTwoCocycleEqPowSmulOfReductionCoboundaryStatement
import Definitions.hex_35.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModLThreeCocycleConditionStatement
import Definitions.hex_aa.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisibleStatement
import Definitions.hex_39.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sha1TorsionLevelFiltrationStatement
import Definitions.hex_6b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCardCokerKerPadicModPowStatement
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Theorems.hex_60.hex_36.Thm_GlobalTheory_TateLimit_chi_loc
import Theorems.hex_2d.hex_89.Thm_GlobalTheory_TateLimit_mem_above
import Theorems.hex_a8.hex_1e.Thm_GlobalTheory_T_exists_decompositionGroup_cyclotomicCharacter_zpow_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.TateLimit
open GlobalTheory.Published GlobalTheory.Published.PoitouTate
attribute [local instance] neZero_prime_pow finite_tdual
variable {l : ℕ} [Fact l.Prime]
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
variable (D : LData F Ω l) (e : ℤ)
  (hF : LocalFinitenessK) (hT : LocalTateDualityK)
  (hN : ∀ r, 0 < r → ∃ j, NineTermExact D.S D.A (redChar D.chi r) j (zr D (e + 1) r)
    (contAction_zr D (e + 1) r))
  (hS : ∀ r, 0 < r → ShaDual D.S D.A (redChar D.chi r) (zr D (e + 1) r))
  (h3 : Subsingleton (Hn (zr D (e + 1) 1) 3))
namespace GlobalTheory.TateLimit
theorem _root_.solution (he : e ≠ 0) : ∃ c : ℕ, ∀ (v : D.S) (a : QZ l),
    (∀ g, qzTw D e (locFam D.S D.A v g) a = a) → (l : ℤ_[l]) ^ c • a = 0 := by
  have h : ∀ v : D.S, ∃ c : ℕ, ∀ a : QZ l,
      (∀ g, qzTw D e (locFam D.S D.A v g) a = a) → (l : ℤ_[l]) ^ c • a = 0 := fun v => by
    obtain ⟨g, hg, hne⟩ := GlobalTheory.T.exists_decompositionGroup_cyclotomicCharacter_zpow_ne_one F Ω l v.1 (D.A v) ((mem_above D v.1).1 v.2) (D.hA v) (-e)
      (neg_ne_zero.2 he)
    have hx : ((cycZ F Ω l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) - 1 ≠ 0 :=
      sub_ne_zero.2 fun h => hne (Units.ext h)
    refine ⟨(((cycZ F Ω l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) - 1).valuation, fun a ha => ?_⟩
    · have h1 : ((D.chi (locFam D.S D.A v ⟨g, hg⟩) ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • a = a := ha ⟨g, hg⟩
      rw [chi_loc] at h1
      have h2 : (((cycZ F Ω l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) - 1) • a = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]; exact h1
      rw [PadicInt.unitCoeff_spec hx, mul_smul] at h2
      exact (Units.isUnit _).smul_eq_zero.1 h2
  choose c hc using h
  obtain ⟨m, hm⟩ := (Set.finite_range c).bddAbove
  refine ⟨m, fun v a ha => ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hm ⟨v, rfl⟩)
  rw [hk, pow_add, mul_smul, hc v a ha, smul_zero]
end GlobalTheory.TateLimit
