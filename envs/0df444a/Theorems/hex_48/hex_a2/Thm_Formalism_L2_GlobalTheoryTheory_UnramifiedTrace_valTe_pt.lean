-- Prove2me | Theorems.hex_48.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_valTe_pt
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.valTe_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:26:49.417486+00:00
-- url     : https://prove2.me/theorems/48a2ffb0-1c98-5466-8bb2-72f65d87d6b2
-- title:
--   Unramified Trace: val Te pt
-- statement:
--   The Unramified Trace construction uses the val Te pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/MulLatticeOne.lean#L74-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/MulLatticeOne.lean#L74-L116

import Definitions.hex_aa.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfSameTe
import Definitions.hex_d6.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_MulLatticeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix
  Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.valTe_pt (T : Forms0 D u) : ValTe T := by sorry
