-- Prove2me | Theorems.hex_35.hex_d1.Thm_GlobalTheory_HWL_Letter_const_mul_letE
-- name    : GlobalTheory.HWL.Letter.const_mul_letE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:09:26.335489+00:00
-- url     : https://prove2.me/theorems/35d1b095-dfc8-5ed9-a68f-fcbf97a060eb
-- title:
--   Letter: const mul let E
-- statement:
--   The Letter construction uses the const mul let E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxUnramifiedActsOnLetterIdempotentImage.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxUnramifiedActsOnLetterIdempotentImage.lean#L50-L55

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Definitions.hex_2a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxUnramifiedActsOnLetterIdempotentImage
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Letter
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.HWL.Letter.const_mul_letE {O : Type} [CommRing O] {n : ℕ} (o : ZMod n → O) (i : ZMod n) :
    (fun j => PowerSeries.C (o j) : LetA O n) * letE i = algebraMap O (LetA O n) (o i) * letE i := by sorry
