-- Prove2me | Theorems.hex_0f.hex_a5.Thm_GlobalTheory_SmallTrace_matOf_single
-- name    : GlobalTheory.SmallTrace.matOf_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:09:17.771487+00:00
-- url     : https://prove2.me/theorems/0fa59ed1-46d9-45a9-9a41-7a6ca4f55e45
-- title:
--   Small Trace: mat Of single
-- statement:
--   The Small Trace construction uses the mat Of single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallTracesDvdSpanImage.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallTracesDvdSpanImage.lean#L61-L65

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
import Definitions.hex_d2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlSpanImageContinuousRepFiniteStatement
import Definitions.hex_16.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfTraceMulEqZeroSemisimpleRepStatement
import Definitions.hex_50.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallTracesDvdSpanImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.Cong GlobalTheory.PsChar
open GlobalTheory GlobalTheory.SmallTrace
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] {a : ℕ}

theorem GlobalTheory.SmallTrace.matOf_single (r : Γ →* GL (Fin a) (PadicAlgCl l)) (g : Γ) :
    matOf r (Finsupp.single g 1) =
      ((r g : GL (Fin a) (PadicAlgCl l)) : Matrix (Fin a) (Fin a) (PadicAlgCl l)) := by sorry
