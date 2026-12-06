-- Prove2me | Theorems.hex_39.hex_48.Thm_GlobalTheory_CompanionTheory_HodgeFormTop_main
-- name    : GlobalTheory.CompanionTheory.HodgeFormTop.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:31:10.976683+00:00
-- url     : https://prove2.me/theorems/39482cf1-1863-5221-a0e6-a8de4a5a47be
-- title:
--   Hodge Form Top: main
-- statement:
--   The Hodge Form Top construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HodgeFormIsoOfBijective.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HodgeFormIsoOfBijective.lean#L55-L60

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_72.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFormIsoOfBijective
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_CompanionTheory_CoordRes_main
import Theorems.hex_42.hex_4b.Thm_GlobalTheory_CompanionTheory_GrForm_main
import Theorems.hex_15.hex_72.Thm_GlobalTheory_CompanionTheory_GrVB_main
import Theorems.hex_aa.hex_6a.Thm_GlobalTheory_CompanionTheory_KFin_main
import Theorems.hex_85.hex_3e.Thm_GlobalTheory_CompanionTheory_LocBC_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HodgeFormTop
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.HT CrystallineSemistableComparison.Om.L2 CrystallineSemistableComparison.Pb

theorem GlobalTheory.CompanionTheory.HodgeFormTop.main : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (a : ℕ),
    (∃ e : CrystallineSemistableComparison.Onto.Om K (CrystallineSemistableComparison.Onto.Sec q ⊤) a →ₗ[K] CrystallineSemistableComparison.Onto.HV q ⊤ a a, CrystallineSemistableComparison.Onto.IsOm q ⊤ a e ∧ Function.Bijective e) →
    ∃ e' : CrystallineSemistableComparison.HT.Hdg q a a ≃ₗ[K] OmU q ⊤ a, CrystallineSemistableComparison.Om.L2.IsOmT q a e' := by sorry
