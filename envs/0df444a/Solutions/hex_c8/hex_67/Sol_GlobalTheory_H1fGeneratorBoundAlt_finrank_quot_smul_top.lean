-- Prove2me | solution 1 for GlobalTheory.H1fGeneratorBoundAlt.finrank_quot_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:27:44.20499+00:00
-- url     : https://prove2.me/submissions/e4be21f4-5521-43a4-bbff-1c953c0e342b

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_25.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlochKatoGeneratorBound
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IotaInjOfTensorInj
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_H1fGeneratorsBis
import Definitions.hex_8c.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraTer
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.H1fGeneratorBoundAlt
open Module
variable {O : Type} [CommRing O]
namespace GlobalTheory.H1fGeneratorBoundAlt
theorem _root_.solution (I : Ideal O) [I.IsMaximal] (N : Type) [AddCommGroup N] [Module O N]
    [Module.Free O N] [Module.Finite O N] :
    finrank (O ⧸ I) (N ⧸ (I • (⊤ : Submodule O N))) = finrank O N := by
  haveI : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (Ideal.IsMaximal.ne_top inferInstance)
  haveI : Nontrivial O := (Ideal.Quotient.mk I).domain_nontrivial
  have e := (TensorProduct.quotTensorEquivQuotSMul N I).extendScalarsOfSurjective
    (S := O ⧸ I) Ideal.Quotient.mk_surjective
  rw [← e.finrank_eq, Module.finrank_baseChange]
end GlobalTheory.H1fGeneratorBoundAlt
