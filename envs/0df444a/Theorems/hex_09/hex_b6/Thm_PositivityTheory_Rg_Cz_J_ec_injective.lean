-- Prove2me | Theorems.hex_09.hex_b6.Thm_PositivityTheory_Rg_Cz_J_ec_injective
-- name    : PositivityTheory.Rg.Cz.J.ec_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:51.396759+00:00
-- url     : https://prove2.me/theorems/09b6f917-b741-5039-8f99-a23354c57595
-- title:
--   J: ec injective
-- statement:
--   The J construction uses the ec injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/TensForm.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/TensForm.lean#L14-L17

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_22.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_TensForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct MatrixOrder ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ}

theorem PositivityTheory.Rg.Cz.J.ec_injective : Function.Injective (ec (V := V) d) := by sorry
