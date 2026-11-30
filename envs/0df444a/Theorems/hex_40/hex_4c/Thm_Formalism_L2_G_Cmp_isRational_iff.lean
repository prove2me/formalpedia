-- Prove2me | Theorems.hex_40.hex_4c.Thm_Formalism_L2_G_Cmp_isRational_iff
-- name    : Formalism.L2.G.Cmp.isRational_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:47:10.009829+00:00
-- url     : https://prove2.me/theorems/404c77c9-9bb7-5852-9f4d-af9572397733
-- title:
--   Cmp: is Rational iff
-- statement:
--   The Cmp construction uses the is Rational iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/YvRatOfValRat.lean#L121-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/YvRatOfValRat.lean#L121-L136

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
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
  (P : Places p O Kf) (α : Type) {LL : Type} [Field LL] (e : LL →+* Kf)

theorem Formalism.L2.G.Cmp.isRational_iff (F : FnP P α) : RatFnP P α e F ↔ IsRat e (evP P α) F := by sorry
