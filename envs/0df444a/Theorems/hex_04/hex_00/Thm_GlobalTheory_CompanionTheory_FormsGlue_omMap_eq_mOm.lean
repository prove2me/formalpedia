-- Prove2me | Theorems.hex_04.hex_00.Thm_GlobalTheory_CompanionTheory_FormsGlue_omMap_eq_mOm
-- name    : GlobalTheory.CompanionTheory.FormsGlue.omMap_eq_mOm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:30:32.545106+00:00
-- url     : https://prove2.me/theorems/0400a3a4-e03f-5ebc-bd57-5f5514d1b4e2
-- title:
--   Forms Glue: om Map eq m Om
-- statement:
--   The Forms Glue construction uses the om Map eq m Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OmMapEqMOm.lean#L23-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OmMapEqMOm.lean#L23-L57

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_2d.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmMapEqMOm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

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
open CategoryTheory AlgebraicGeometry Opposite GlobalTheory.CechDR GlobalTheory.HodgeCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormsGlue
variable {K : Type} [CommRing K] {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem GlobalTheory.CompanionTheory.FormsGlue.omMap_eq_mOm (φ : A →ₐ[K] B) (h : SemiHom (RingHom.id K) (φ : A →+* B)) (a : ℕ) (ω : CrystallineSemistableComparison.Onto.Om K A a) :
    CrystallineSemistableComparison.Onto.omMap φ a ω = h.mOm a ω := by sorry
