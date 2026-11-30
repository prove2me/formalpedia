-- Prove2me | Theorems.hex_3f.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_natAbs_norm_eq_prod
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.natAbs_norm_eq_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:18:15.172252+00:00
-- url     : https://prove2.me/theorems/3f3cdafb-3986-5bbb-92e8-758b7b867a4b
-- title:
--   Cc: nat Abs norm eq prod
-- statement:
--   The Cc construction uses the nat Abs norm eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L14-L23

import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.natAbs_norm_eq_prod (x : 𝓞 E) :
    ((Algebra.norm ℤ x).natAbs : ℝ) = ∏ φ : E →+* ℂ, ‖φ (x : E)‖ := by sorry
