-- Prove2me | Theorems.hex_20.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_glChar_pow
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.glChar_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:09:09.934849+00:00
-- url     : https://prove2.me/theorems/20194814-30d2-516e-8ffa-1ff98b4761ff
-- title:
--   Trace Integrality: gl Char pow
-- statement:
--   The Trace Integrality construction uses the gl Char pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L103-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L103-L121

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable (K : Type) [Field K] [CharZero K] {n : ℕ} (χ : GL (Fin n) K →* K)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.glChar_pow (N : ℤ) (hs : ∀ t : Kˣ, χ (brpSc K t) = (t : K) ^ N) (g : GL (Fin n) K) :
    χ g ^ n = ((g : Matrix (Fin n) (Fin n) K).det) ^ N := by sorry
