-- Prove2me | Theorems.hex_38.hex_99.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_smul_left
-- name    : Formalism.L2.GlobalTheoryTheory.Br.hform_smul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:22:50.595021+00:00
-- url     : https://prove2.me/theorems/3899fe7d-a2b4-41cc-a4ff-ffb691302bf1
-- title:
--   Br: hform smul left
-- statement:
--   The Br construction uses the hform smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/LengthInverseBound.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/LengthInverseBound.lean#L21-L24

import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Mathlib
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_ce.hex_96.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound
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
open NumberField Formalism.UG
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)

theorem Formalism.L2.GlobalTheoryTheory.Br.hform_smul_left (r : E) (x y : Fin n → E) : hform σ J (r • x) y = σ r * hform σ J x y := by sorry
