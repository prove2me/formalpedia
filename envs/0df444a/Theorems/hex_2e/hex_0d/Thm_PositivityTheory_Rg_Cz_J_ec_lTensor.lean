-- Prove2me | Theorems.hex_2e.hex_0d.Thm_PositivityTheory_Rg_Cz_J_ec_lTensor
-- name    : PositivityTheory.Rg.Cz.J.ec_lTensor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:47.993964+00:00
-- url     : https://prove2.me/theorems/2e0d6daa-ee29-58c2-a044-7b64b7f8b867
-- title:
--   J: ec l Tensor
-- statement:
--   The J construction uses the ec l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/TensForm.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/TensForm.lean#L19-L26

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

theorem PositivityTheory.Rg.Cz.J.ec_lTensor (T : Matrix (Fin d) (Fin d) ℂ) (x : V ⊗[ℂ] (Fin d → ℂ)) (k : Fin d) :
    ec d ((Matrix.toLin' T).lTensor V x) k = ∑ j, T k j • ec d x j := by sorry
