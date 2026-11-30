-- Prove2me | solution 1 for GlobalTheory.KumDlog.int_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:02.522249+00:00
-- url     : https://prove2.me/submissions/f8f5d3bd-f0fa-4467-801c-7194ff61653f

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Theorems.hex_69.hex_51.Thm_GlobalTheory_KumDlog_int_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.KumDlog
theorem _root_.solution (k : ℕ) : IsInt p (k : Ω) := by
  simpa using (int_alg (k : O0 p) : IsInt p (algebraMap (O0 p) Ω _))
end GlobalTheory.KumDlog
