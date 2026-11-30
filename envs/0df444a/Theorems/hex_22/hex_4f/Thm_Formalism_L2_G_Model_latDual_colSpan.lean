-- Prove2me | Theorems.hex_22.hex_4f.Thm_Formalism_L2_G_Model_latDual_colSpan
-- name    : Formalism.L2.G.Model.latDual_colSpan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:29:31.895637+00:00
-- url     : https://prove2.me/theorems/224f7a19-753a-4f69-ab7b-c3cc7a4cde95
-- title:
--   Model: lat Dual col Span
-- statement:
--   The Model construction uses the lat Dual col Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideEdge.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideEdge.lean#L13-L35

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.MainNotions.Pf14
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.L2.G.Model.latDual_colSpan (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) :
    latDual (colSpan W g) = colSpan W (g⁻¹).transpose := by sorry
