-- Prove2me | solution 1 for Formalism.L2.Col.twAnPhi_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:02:45.727382+00:00
-- url     : https://prove2.me/submissions/01ea9205-cf25-4f98-9e94-e850ec295682

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [CharZero E] [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.Col
theorem _root_.solution {q A : ℕ} (hq : (q : E) ≠ 0) : Function.Injective (twAnPhi (E := E) q A) := by
  intro i j h
  unfold twAnPhi at h
  have := (div_left_inj' (pow_ne_zero A hq)).1 h
  exact_mod_cast this
end Formalism.L2.Col
