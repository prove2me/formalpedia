-- Prove2me | Theorems.hex_1a.hex_0a.Thm_Formalism_L2_G_Cmp_colSpan_map
-- name    : Formalism.L2.G.Cmp.colSpan_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:41:46.586365+00:00
-- url     : https://prove2.me/theorems/1a0a866b-eb4c-59e0-b4d7-838bb8a0c376
-- title:
--   Cmp: col Span map
-- statement:
--   The Cmp construction uses the col Span map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ColSpanMap.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ColSpanMap.lean#L10-L15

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

theorem Formalism.L2.G.Cmp.colSpan_map {R K : Type} [CommRing R] [Field K] [Algebra R K] {k : ℕ} (A g : Matrix (Fin k) (Fin k) K) :
    (colSpan R g).map ((Matrix.mulVecLin A).restrictScalars R) = colSpan R (A * g) := by sorry
