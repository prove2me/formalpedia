-- Prove2me | Theorems.hex_13.hex_bb.Thm_CrystallineSemistableComparison_Om_Nt2F_lerayI_apply
-- name    : CrystallineSemistableComparison.Om.Nt2F.lerayI_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:30:52.656855+00:00
-- url     : https://prove2.me/theorems/13bb62d1-1789-50f9-97c4-50f9dfa5a543
-- title:
--   Nt2 F: leray I apply
-- statement:
--   The Nt2 F construction uses the leray I apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/FormToCOBijectiveI.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/FormToCOBijectiveI.lean#L38-L40

import Mathlib
import Definitions.hex_fa.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_BridgeLApply
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_cc.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechFormsAddSmulStatement
import Definitions.hex_fc.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechBijectiveStatement
import Definitions.hex_86.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechSmulStatement
import Definitions.hex_b3.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_FormCochPullPf
import Definitions.hex_25.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PfPull
import Definitions.hex_c7.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_FormToCOBijectiveI
import Theorems.hex_97.hex_86.Thm_CrystallineSemistableComparison_Om_Cech_cechOmAdd_smul
import Theorems.hex_58.hex_73.Thm_CrystallineSemistableComparison_Om_Nt2_cov_aff
import Theorems.hex_83.hex_12.Thm_GlobalTheory_CompanionTheory_OmCech_cechOmAdd_smul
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
open CategoryTheory AlgebraicGeometry GlobalTheory.CechDR GlobalTheory.HodgeCoh
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Nt2F
open CrystallineSemistableComparison.Om.Glob CrystallineSemistableComparison.Om.Cech CrystallineSemistableComparison.Om.Nt2

theorem CrystallineSemistableComparison.Om.Nt2F.lerayI_apply (hA : type_of% (@CrystallineSemistableComparison.Om.Cech.cechOmAdd_smul _)) {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (U : Pb.Cov q) (a j : ℕ) (y : CO q U.U a j) :
    lerayI hA q U a j y = cechOmAdd q U.U U.cover (cov_aff U) a j y := by sorry
