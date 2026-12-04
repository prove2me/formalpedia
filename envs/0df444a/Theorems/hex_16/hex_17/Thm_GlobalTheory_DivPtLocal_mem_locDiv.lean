-- Prove2me | Theorems.hex_16.hex_17.Thm_GlobalTheory_DivPtLocal_mem_locDiv
-- name    : GlobalTheory.DivPtLocal.mem_locDiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:04:28.327351+00:00
-- url     : https://prove2.me/theorems/1617ed7f-b96f-5d2b-8bd8-e4f3b983ec2e
-- title:
--   Div Pt Local: mem loc Div
-- statement:
--   The Div Pt Local construction uses the mem loc Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsIotaAt.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsIotaAt.lean#L33-L34

import Mathlib
import Definitions.hex_24.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousComplEquivSymm
import Definitions.hex_26.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsIotaAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DivPtLocal
variable {E : Type} [Field E] [NumberField E] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.DivPtLocal.mem_locDiv {N m n : ℕ} {X : Matrix (Fin m) (Fin n) (w.adicCompletion E)} :
    X ∈ locDiv w N m n ↔ ∀ i j, (N : w.adicCompletion E) * X i j ∈ w.adicCompletionIntegers E := by sorry
