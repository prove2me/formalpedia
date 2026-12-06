-- Prove2me | Theorems.hex_46.hex_12.Thm_GlobalTheory_ThKOrthVInt_norm_le_qht_of_le_ht
-- name    : GlobalTheory.ThKOrthVInt.norm_le_qht_of_le_ht
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:51:29.159361+00:00
-- url     : https://prove2.me/theorems/46124e7a-a85d-5a1a-a02f-8f6e69d2bb97
-- title:
--   Th KOrth VInt: norm le qht of le ht
-- statement:
--   The Th KOrth VInt construction uses the norm le qht of le ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureFundDomLtTopSmul.lean#L66-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureFundDomLtTopSmul.lean#L66-L84

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.ThKOrthVInt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThKOrthVInt.norm_le_qht_of_le_ht {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {g : UA σ J → ℂ}
    (hgi : ∀ γ ∈ ratU σ J, ∀ x, g (γ * x) = g x) {C : ℝ} {k : ℕ} (hC : ∀ h, ‖g h‖ ≤ C * (ht h : ℝ) ^ k) (h : UA σ J) :
    ‖g h‖ ≤ max C 0 * (qht h : ℝ) ^ k := by sorry
