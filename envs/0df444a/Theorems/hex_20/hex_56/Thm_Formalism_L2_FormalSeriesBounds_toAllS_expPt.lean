-- Prove2me | Theorems.hex_20.hex_56.Thm_Formalism_L2_FormalSeriesBounds_toAllS_expPt
-- name    : Formalism.L2.FormalSeriesBounds.toAllS_expPt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T10:29:18.357856+00:00
-- url     : https://prove2.me/theorems/2056310e-761b-58dd-91a2-129429785be6
-- title:
--   Formal Series Bounds: to All S exp Pt
-- statement:
--   The Formal Series Bounds construction uses the to All S exp Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ValueEquationOfProjectors.lean#L129-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ValueEquationOfProjectors.lean#L129-L145

import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
import Definitions.hex_dc.hex_7c.Def_Formalism_LocalToGlobal_CharacterGerms_ValueEquationOfProjectors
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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]

theorem Formalism.L2.FormalSeriesBounds.toAllS_expPt (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) (o : Orb) (g : Fin 2) (i : Fin dd) :
    toAllS o ((Y.raw (p o)).expPt g i) = VP.exAt Y (zePart Y p (o, g)) i := by sorry
