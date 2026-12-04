-- Prove2me | Theorems.hex_07.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_iXc
-- name    : Formalism.L2.GlobalTheoryTheory.Br.hform_iXc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:25:15.718723+00:00
-- url     : https://prove2.me/theorems/07b2abbd-bdb8-5ce5-935e-e55b259eb6e3
-- title:
--   Br: hform i Xc
-- statement:
--   The Br construction uses the hform i Xc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/HformSmulRightB.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/HformSmulRightB.lean#L84-L88

import Definitions.hex_5d.hex_f5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_RestrictionSymmetric
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_8d.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_HformSmulRightB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.Br.hform_iXc (x y : Fin (D.R.N D.R.m - 1) → D.host.E) :
    hform (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl) (iXc D x) (iXc D y) =
      hform (sigD D : D.host.E →+* D.host.E) (gramP D) x y := by sorry
