-- Prove2me | Theorems.hex_28.hex_95.Thm_Formalism_L2_Col_hqG_re
-- name    : Formalism.L2.Col.hqG_re
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:21:47.638781+00:00
-- url     : https://prove2.me/theorems/2895f5f6-70ec-5c63-ad45-0e11841274b8
-- title:
--   Col: hq G re
-- statement:
--   The Col construction uses the hq G re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LastVectorMemSpan.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LastVectorMemSpan.lean#L80-L82

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_e8.hex_4e.Def_Formalism_LocalToGlobal_HermitianForms_BothLemmas
import Definitions.hex_84.hex_21.Def_Formalism_LocalToGlobal_Columns_LastVectorMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec}

theorem Formalism.L2.Col.hqG_re (i : ℕ) (hi : i ≤ D.R.m) (g : UJ (CF.sigD D : D.host.E →+* D.host.E) (CF.gramN D i hi)) :
    Formalism.L2.Forms.reGL (CF.rankN D i hi) D.host.E (Formalism.L2.Herm.toGLb (D.sp.X i).frame (hqG i hi g).1) = g.1 := by sorry
