-- Prove2me | Theorems.hex_3d.hex_1d.Thm_Formalism_L2_G_Cmp_cmpF_apply
-- name    : Formalism.L2.G.Cmp.cmpF_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:34:57.987447+00:00
-- url     : https://prove2.me/theorems/3d1df428-a39b-5002-a32c-5c5bc26ee298
-- title:
--   Cmp: cmp F apply
-- statement:
--   The Cmp construction uses the cmp F apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanRec.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanRec.lean#L48-L48

import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
import Definitions.hex_36.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanRec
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) (α : Type) {LL : Type} [Field LL] (e : LL →+* Kf) (Mi : Submodule O (FnP P α))

theorem Formalism.L2.G.Cmp.cmpF_apply (x : FormsLL P α e Mi) : cmpF P α e Mi x = x.1 := by sorry
