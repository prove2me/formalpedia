-- Prove2me | Theorems.hex_0c.hex_b0.Thm_Formalism_L2_GenusGluing_Gen_locToAd_of
-- name    : Formalism.L2.GenusGluing.Gen.locToAd_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:44:02.669505+00:00
-- url     : https://prove2.me/theorems/0cb0e665-e5ba-51d3-8c85-defe7abe06db
-- title:
--   Gen: loc To Ad of
-- statement:
--   The Gen construction uses the loc To Ad of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/AsmOfMemComplF.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/AsmOfMemComplF.lean#L103-L105

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_17.hex_f2.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_AsmOfMemComplF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct

theorem Formalism.L2.GenusGluing.Gen.locToAd_of (hG : GenusToPoint) : LocToAd := by sorry
