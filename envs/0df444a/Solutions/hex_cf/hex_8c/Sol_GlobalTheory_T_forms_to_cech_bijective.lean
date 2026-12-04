-- Prove2me | solution 1 for GlobalTheory.T.forms_to_cech_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:54:51.706484+00:00
-- url     : https://prove2.me/submissions/466bd7d1-b288-47df-aac4-e562298a563f

import Mathlib
import Definitions.hex_8c.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechBijective
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_fc.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechBijectiveStatement
import Theorems.hex_61.hex_d2.Thm_GlobalTheory_CompanionTheory_OmCech_formToCO_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type}
    (U : ι → X.Opens) (hUaff : ∀ (n : ℕ) (i : Fin (n + 1) → ι), IsAffineOpen (⨅ a, U (i a))) (a j : ℕ),
    Function.Bijective (formToCO q U a j) := by
  first | exact @GlobalTheory.CompanionTheory.OmCech.formToCO_bijective | exact GlobalTheory.CompanionTheory.OmCech.formToCO_bijective | (intros; apply GlobalTheory.CompanionTheory.OmCech.formToCO_bijective <;> assumption)
end _root_.GlobalTheory.T
