-- Prove2me | solution 1 for GlobalTheory.TateLimit.local_zr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:29:14.018179+00:00
-- url     : https://prove2.me/submissions/13cd2785-e982-40e2-9434-02aa276499ad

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
import Theorems.hex_94.hex_c8.Thm_GlobalTheory_TateLimit_redChar_coe
import Theorems.hex_b7.hex_cd.Thm_GlobalTheory_TateLimit_finite_cohomology_and_card_H2_eq_card_H0_dual
import Theorems.hex_60.hex_36.Thm_GlobalTheory_TateLimit_chi_loc
import Theorems.hex_2d.hex_89.Thm_GlobalTheory_TateLimit_mem_above
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd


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
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] GlobalTheory.TateLimit.neZero_prime_pow
attribute [local instance] GlobalTheory.TateLimit.finite_tdual
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
namespace GlobalTheory.TateLimit
theorem _root_.solution (hF : LocalFinitenessK) (hT : LocalTateDualityK) (D : LData F Ω l) (n : ℤ)
    (v : D.S) (r : ℕ) (hr : 0 < r) :
    Finite (H1 ((zr D n r).comp (locFam D.S D.A v))) ∧
    Finite (H2 ((zr D n r).comp (locFam D.S D.A v))) ∧
    Subsingleton (Hn ((zr D n r).comp (locFam D.S D.A v)) 3) ∧
    Nat.card (H2 ((zr D n r).comp (locFam D.S D.A v))) =
      Nat.card (H0 ((zd D n r).comp (locFam D.S D.A v))) :=
  finite_cohomology_and_card_H2_eq_card_H0_dual hF hT v.1 (D.A v) ((mem_above D v.1).1 v.2) (D.hA v) r hr _ _
    ((contAction_zr D n r).comp' (continuous_locFam D.S D.A v)) _ fun g φ m => by
      change ((redChar D.chi r (locFam D.S D.A v g) : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) * _ = _
      rw [redChar_coe, chi_loc, ← map_inv]
      rfl
end GlobalTheory.TateLimit
