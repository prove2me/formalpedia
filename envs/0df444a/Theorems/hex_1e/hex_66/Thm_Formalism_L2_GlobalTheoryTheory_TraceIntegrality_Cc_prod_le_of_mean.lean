-- Prove2me | Theorems.hex_1e.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_prod_le_of_mean
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.prod_le_of_mean
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:18:15.731291+00:00
-- url     : https://prove2.me/theorems/1e661bab-7772-5bff-a5ad-0eb62a93ff1b
-- title:
--   Cc: prod le of mean
-- statement:
--   The Cc construction uses the prod le of mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L76-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L76-L103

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
variable {E : Type} [Field E] [NumberField E] [StarRing E]
open Formalism.BasicNotions

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.prod_le_of_mean (S : HSpace E) {k : ℕ} (x : Fin k → S.V) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : ∀ c, meanAbs (S.hT (x c) (x c)) ≤ ρ) :
    ∏ φ : E →+* ℂ, ∏ c, ‖φ (S.hT (x c) (x c))‖ ≤ ρ ^ (Module.finrank ℚ E * k) := by sorry
