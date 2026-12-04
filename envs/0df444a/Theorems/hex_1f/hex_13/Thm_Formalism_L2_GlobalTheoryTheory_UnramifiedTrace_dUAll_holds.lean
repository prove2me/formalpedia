-- Prove2me | Theorems.hex_1f.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_dUAll_holds
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dUAll_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:26:43.20248+00:00
-- url     : https://prove2.me/theorems/1f130812-89be-5591-b5d2-29c5aca545f2
-- title:
--   Unramified Trace: d UAll holds
-- statement:
--   The Unramified Trace construction uses the d UAll holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/MulLatticeOne.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/MulLatticeOne.lean#L118-L119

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

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dUAll_holds : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.DUAll := by sorry
