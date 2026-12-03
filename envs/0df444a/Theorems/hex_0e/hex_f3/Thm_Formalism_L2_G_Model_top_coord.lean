-- Prove2me | Theorems.hex_0e.hex_f3.Thm_Formalism_L2_G_Model_top_coord
-- name    : Formalism.L2.G.Model.top_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:38:33.899178+00:00
-- url     : https://prove2.me/theorems/0ef377ac-85c9-5c77-88f2-f69026491349
-- title:
--   Model: top coord
-- statement:
--   The Model construction uses the top coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Sandwich.lean#L61-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Sandwich.lean#L61-L104

import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (k : ℕ) (ν : Fin k → ℕ)
variable {k ν}

theorem Formalism.L2.G.Model.top_coord [CharZero (KK O)] (hν : Antitone ν) (y0 : MvPolynomial (Fin k × Fin k) O)
    (hy0 : y0 ∈ dualWeyl O k k ν) :
    ∃ c : O, ∃ z ∈ otherWts (EV (KK O) k ν) (fun a => (ν a : ℤ)),
      (z : PK (KK O) k) = map (algebraMap O (KK O)) y0 - algebraMap O (KK O) c • hw (KK O) le_rfl ν := by sorry
