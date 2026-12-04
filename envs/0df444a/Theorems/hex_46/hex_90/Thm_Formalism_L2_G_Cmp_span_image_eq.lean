-- Prove2me | Theorems.hex_46.hex_90.Thm_Formalism_L2_G_Cmp_span_image_eq
-- name    : Formalism.L2.G.Cmp.span_image_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:40.086405+00:00
-- url     : https://prove2.me/theorems/469087e1-db77-5141-9a91-24e43bace0f1
-- title:
--   Cmp: span image eq
-- statement:
--   The Cmp construction uses the span image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/SpanImageEq.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/SpanImageEq.lean#L15-L41

import Definitions.hex_74.hex_cb.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainKMem
import Definitions.hex_36.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanRec
import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) (α : Type) {LL : Type} [Field LL] (e : LL →+* Kf) (Mi : Submodule O (FnP P α))

theorem Formalism.L2.G.Cmp.span_image_eq {V : Type} [AddCommGroup V] [Module LL V] (A : Subring LL)
    (hA : ∀ a ∈ A, e a ∈ Set.range (algebraMap O Kf)) (phi : V ≃ₗ[LL] FormsLL P α e Mi) (S : Set V)
    (hlat : ∀ x, (phi x).1 ∈ Mi ↔ x ∈ Submodule.span A S) (hd : MRatSpan P α e Mi) :
    Submodule.span O ((fun x => (phi x).1) '' S) = Mi := by sorry
