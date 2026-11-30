-- Prove2me | Theorems.hex_26.hex_71.Thm_GlobalTheory_CompanionTheory_TiltFacts_norm_pFlat_eq
-- name    : GlobalTheory.CompanionTheory.TiltFacts.norm_pFlat_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:56.774893+00:00
-- url     : https://prove2.me/theorems/2671c348-3047-5b9a-9c50-2d3b8d576a12
-- title:
--   Tilt Facts: norm p Flat eq
-- statement:
--   The Tilt Facts construction uses the norm p Flat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRingFacts.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRingFacts.lean#L20-L21

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_5e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiltFacts
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.TiltFacts.norm_pFlat_eq : ‖(pFlat l : PreTilt (normInteger ℂ_[l]) l)‖ = ‖(l : ℂ_[l])‖ := by sorry
