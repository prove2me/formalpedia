-- Prove2me | Theorems.hex_3e.hex_83.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_actAll_mem_intSpanAtG
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.actAll_mem_intSpanAtG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:20:15.519869+00:00
-- url     : https://prove2.me/theorems/3e834caf-7572-5ea9-8f7e-27b56871b140
-- title:
--   Col Val S: act All mem int Span At G
-- statement:
--   The Col Val S construction uses the act All mem int Span At G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ActAllMemIntSpanAtG.lean#L240-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ActAllMemIntSpanAtG.lean#L240-L291

import Definitions.hex_d0.hex_ad.Def_Formalism_LocalToGlobal_GlobalTheory_ElemZeroZeroMulApply
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.GradedWeylDivisibility
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) {Tau : Type} [Fintype Tau] (w : Pl.Pl) {n : ℕ}
  (lam : Tau → DomWeight n)

theorem Formalism.L2.GlobalTheoryTheory.ColValS.actAll_mem_intSpanAtG (k : Tau → Matrix (Fin n) (Fin n) (intW Pl w))
    (hk : ∀ τ, IsUnit (k τ).det) {p : MvPolynomial (Tau × Fin n × Fin n) LL}
    (hp : p ∈ Formalism.MainNotions.flipTwoThree.IntSpanAtG Pl w lam) :
    Formalism.MainNotions.flipTwoThree.actAll lam (fun τ => (k τ).map (intW Pl w).subtype) p ∈ Formalism.MainNotions.flipTwoThree.IntSpanAtG Pl w lam := by sorry
