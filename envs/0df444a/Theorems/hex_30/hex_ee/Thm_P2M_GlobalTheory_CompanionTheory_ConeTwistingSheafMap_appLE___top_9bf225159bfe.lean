-- Prove2me | Theorems.hex_30.hex_ee.Thm_P2M_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_appLE___top_9bf225159bfe
-- name    : P2M_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_appLE___top_9bf225159bfe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:44:09.969241+00:00
-- url     : https://prove2.me/theorems/30eeaf6c-bd10-564e-a3ba-30e82fa274f3
-- title:
--   P2 M Global Theory Companion Theory Cone Twisting Sheaf Map app LE   top 9bf225159bfe: P2 M Global Theory Companion Theory Cone Twisting Sheaf Map app LE   top 9bf225159bfe
-- statement:
--   The P2 M Global Theory Companion Theory Cone Twisting Sheaf Map app LE   top 9bf225159bfe construction uses the P2 M Global Theory Companion Theory Cone Twisting Sheaf Map app LE   top 9bf225159bfe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTwistingLineDataProjective.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTwistingLineDataProjective.lean#L29-L33

import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
import Definitions.hex_a1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLineDataTwistingSheaf
import Definitions.hex_eb.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTwistingLineDataProjective
import Theorems.hex_6b.hex_a3.Thm_GlobalTheory_CompanionTheory_LineCech_isLB_pullC
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_CompanionTheory_LineCech_uc_of_charts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CompanionTheory.LineCech (pl pl_pl pl_congr pullC isLB_pullC toLine uc uc_of_charts fc Yc ι_fc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTwistingSheafMap
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_appLE___top_9bf225159bfe {Z : Scheme.{0}} {U : Z.Opens} {g : U.toScheme ⟶ Z} (hg : g = U.ι) (e : ⊤ ≤ g ⁻¹ᵁ U) :
    g.appLE U ⊤ e = U.topIso.inv := by sorry

alias «GlobalTheory».«CompanionTheory».«ConeTwistingSheafMap».«appLE_ι_top» := P2M_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_appLE___top_9bf225159bfe
