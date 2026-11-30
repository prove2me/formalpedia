-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.linAct_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:44:54.602672+00:00
-- url     : https://prove2.me/submissions/9434982d-133b-4f46-a008-0a6e8707dd7e

import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
import Definitions.hex_7a.hex_bd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {ι : Type} (φ : Pt C 1 dd) (s : Finset ι) (x : ι → Fin dd → C) :
    linAct φ (∑ c ∈ s, x c) = ∑ c ∈ s, linAct φ (x c) := by
  funext i
  simp only [linAct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm
end Formalism.L2.FormalSeriesBounds.VP
