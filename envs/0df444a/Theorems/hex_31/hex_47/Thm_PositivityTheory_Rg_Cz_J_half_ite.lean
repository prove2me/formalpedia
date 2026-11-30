-- Prove2me | Theorems.hex_31.hex_47.Thm_PositivityTheory_Rg_Cz_J_half_ite
-- name    : PositivityTheory.Rg.Cz.J.half_ite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:37:24.880121+00:00
-- url     : https://prove2.me/theorems/314743fa-028e-557f-b149-debadf614d4e
-- title:
--   J: half ite
-- statement:
--   The J construction uses the half ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/CoordConjAtEmb.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/CoordConjAtEmb.lean#L59-L62

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_e2.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_CoordConjAtEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J

theorem PositivityTheory.Rg.Cz.J.half_ite (P : Prop) [Decidable P] (u v : ℂ) :
    (1 / 2 : ℂ) * ((if P then u else 0) - Complex.I * (if P then v else 0)) =
      if P then (1 / 2 : ℂ) * (u - Complex.I * v) else 0 := by sorry
