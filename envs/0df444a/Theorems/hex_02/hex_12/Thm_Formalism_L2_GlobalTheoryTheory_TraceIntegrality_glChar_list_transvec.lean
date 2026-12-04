-- Prove2me | Theorems.hex_02.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_glChar_list_transvec
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.glChar_list_transvec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:53:53.480993+00:00
-- url     : https://prove2.me/theorems/0212a2de-fcd9-5a46-9293-2231f4824fd3
-- title:
--   Trace Integrality: gl Char list transvec
-- statement:
--   The Trace Integrality construction uses the gl Char list transvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L95-L101

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.glChar_list_transvec (L : List (Matrix.TransvectionStruct (Fin n) K)) :
    χ (L.map fun t => brpGL K t.toMatrix (by rw [t.det]; exact isUnit_one)).prod = 1 := by sorry
