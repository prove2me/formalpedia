-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevelOne.wm_artinian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:48:32.184725+00:00
-- url     : https://prove2.me/submissions/a50e795b-4128-4c09-9a0f-f1ab364ff5d8

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_bf.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthWittCohomology
import Theorems.hex_25.hex_cd.Thm_GlobalTheory_CompanionTheory_LevelOne_span_l_isMaximal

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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevelOne
universe w w'
variable (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] [PerfectRing k l]
namespace GlobalTheory.CompanionTheory.LevelOne
theorem _root_.solution : IsArtinianRing (Wc.Wm l k 1) := by
  haveI := span_l_isMaximal l k
  letI := Ideal.Quotient.field (Ideal.span {(l : WittVector l k) ^ 1})
  infer_instance
end GlobalTheory.CompanionTheory.LevelOne
