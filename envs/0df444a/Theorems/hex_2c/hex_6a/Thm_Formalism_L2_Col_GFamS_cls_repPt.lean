-- Prove2me | Theorems.hex_2c.hex_6a.Thm_Formalism_L2_Col_GFamS_cls_repPt
-- name    : Formalism.L2.Col.GFamS.cls_repPt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:45:17.796487+00:00
-- url     : https://prove2.me/theorems/2c6ac36f-ff83-50ef-aeda-6ec0a72191e6
-- title:
--   GFam S: cls rep Pt
-- statement:
--   The GFam S construction uses the cls rep Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSEv.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSEv.lean#L24-L26

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_16.hex_0c.Thm_Formalism_L2_Col_GFam_cls_repPt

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.L2.Col.GFamS.cls_repPt (F : GFamS K) (c : F.Cl) : F.cls (F.repPt c) = c := by sorry
