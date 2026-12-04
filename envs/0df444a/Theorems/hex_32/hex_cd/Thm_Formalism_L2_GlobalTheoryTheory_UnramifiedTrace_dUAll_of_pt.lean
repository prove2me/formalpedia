-- Prove2me | Theorems.hex_32.hex_cd.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_dUAll_of_pt
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dUAll_of_pt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:26:43.588775+00:00
-- url     : https://prove2.me/theorems/32cd9c0f-66fd-571e-a17f-72792684c662
-- title:
--   Unramified Trace: d UAll of pt
-- statement:
--   The Unramified Trace construction uses the d UAll of pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DUAllOfPt.lean#L74-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DUAllOfPt.lean#L74-L74

import Definitions.hex_71.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DuFormulaOfFibreCount
import Definitions.hex_aa.hex_b6.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_CardFilterSubtype
import Definitions.hex_91.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfPt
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dUAll_of_pt (h : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), DUPt0F T) : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.DUAll := by sorry
