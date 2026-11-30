-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.qS_succ_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:54.088097+00:00
-- url     : https://prove2.me/submissions/ede7c8b6-7f08-4ef9-9987-7d0c6be6872f

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.AlmostEt.Inhab
theorem _root_.solution (T : Tower p Ω) (n : ℕ) : qS T (n + 1) ^ p = qS T n :=
  Subtype.ext (T.qpow n)
end GlobalTheory.AlmostEt.Inhab
