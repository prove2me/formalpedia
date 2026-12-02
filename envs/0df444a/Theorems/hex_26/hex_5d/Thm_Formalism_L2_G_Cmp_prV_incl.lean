-- Prove2me | Theorems.hex_26.hex_5d.Thm_Formalism_L2_G_Cmp_prV_incl
-- name    : Formalism.L2.G.Cmp.prV_incl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:54:11.019447+00:00
-- url     : https://prove2.me/theorems/265d93a2-c857-5da4-acb1-75838039d8a8
-- title:
--   Cmp: pr V incl
-- statement:
--   The Cmp construction uses the pr V incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ColSpanMap.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ColSpanMap.lean#L19-L22

import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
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
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.G.Cmp.prV_incl (w : HeightOneSpectrum (𝓞 F)) :
    (prV (E := E) w).comp (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) = inclE (F := F) (w.adicCompletion F) := by sorry
