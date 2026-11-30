-- Prove2me | Theorems.hex_43.hex_73.Thm_GlobalTheory_CompanionTheory_TiltFacts_exists_rt_dvd
-- name    : GlobalTheory.CompanionTheory.TiltFacts.exists_rt_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:48:21.457021+00:00
-- url     : https://prove2.me/theorems/4373386f-3bfc-5e0b-b3e0-07ebf4dc3bfc
-- title:
--   Tilt Facts: exists rt dvd
-- statement:
--   The Tilt Facts construction uses the exists rt dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRingFacts.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRingFacts.lean#L41-L52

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

theorem GlobalTheory.CompanionTheory.TiltFacts.exists_rt_dvd (a : CrystallineSemistableComparison.Ob l) (ha : ¬ IsUnit a) : ∃ k : ℕ, CrystallineSemistableComparison.D.rt l k ∣ a := by sorry
