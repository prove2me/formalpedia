-- Prove2me | Theorems.hex_38.hex_42.Thm_Formalism_L2_G_Model_dualWeyl_le_prod
-- name    : Formalism.L2.G.Model.dualWeyl_le_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:29:58.708934+00:00
-- url     : https://prove2.me/theorems/3842325e-3caf-52ee-9661-a4116230a3d3
-- title:
--   Model: dual Weyl le prod
-- statement:
--   The Model construction uses the dual Weyl le prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L246-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L246-L254

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

theorem Formalism.L2.G.Model.dualWeyl_le_prod (R : Type) [CommRing R] [IsDomain R] (r n : ℕ) (ν ν' : Fin n → ℕ) (hν : Antitone ν)
    (hν' : Antitone ν') : dualWeyl R r n (ν + ν') ≤ ProdSpan R r n ν ν' := by sorry
