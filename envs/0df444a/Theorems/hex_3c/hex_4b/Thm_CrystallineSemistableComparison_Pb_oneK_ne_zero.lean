-- Prove2me | Theorems.hex_3c.hex_4b.Thm_CrystallineSemistableComparison_Pb_oneK_ne_zero
-- name    : CrystallineSemistableComparison.Pb.oneK_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:06:35.343313+00:00
-- url     : https://prove2.me/theorems/3c4b2ffc-df65-5fd4-8d27-93b6e6bf80bb
-- title:
--   Pb: one K ne zero
-- statement:
--   The Pb construction uses the one K ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/OneKNeZero.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/OneKNeZero.lean#L17-L18

import Mathlib
import Definitions.hex_f8.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitClassNeZeroOfNonemptyStatement
import Definitions.hex_02.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineGradedQuotientVanishAboveDimStatement
import Definitions.hex_45.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupPowerSmulStatement
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_78.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_OneKNeZero
import Theorems.hex_37.hex_dd.Thm_GlobalTheory_CompanionTheory_ConeOne_oneK_ne_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb

theorem CrystallineSemistableComparison.Pb.oneK_ne_zero : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)), Nonempty X →
    oneK q ≠ 0 := by sorry
