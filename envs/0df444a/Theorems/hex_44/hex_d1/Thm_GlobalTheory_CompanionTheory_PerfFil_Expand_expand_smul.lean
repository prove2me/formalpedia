-- Prove2me | Theorems.hex_44.hex_d1.Thm_GlobalTheory_CompanionTheory_PerfFil_Expand_expand_smul
-- name    : GlobalTheory.CompanionTheory.PerfFil.Expand.expand_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:51:30.84876+00:00
-- url     : https://prove2.me/theorems/44d1448c-2a4f-5315-ae63-2d7de7e937d7
-- title:
--   Expand: expand smul
-- statement:
--   The Expand construction uses the expand smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExpansionSurjectiveAdditiveLinear.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExpansionSurjectiveAdditiveLinear.lean#L101-L105

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_0b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationSpanDividedPowers
import Definitions.hex_8d.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionSurjectiveAdditiveLinear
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil GlobalTheory.CompanionTheory.PerfFil.Expand
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)

theorem GlobalTheory.CompanionTheory.PerfFil.Expand.expand_smul (a : A.A) (c : ℕ →₀ A.A) : A.expand (a • c) = A.aTo1 a * A.expand c := by sorry
