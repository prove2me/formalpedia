-- Prove2me | solution 1 for GlobalTheory.SplitLagrF.prof_heis_aC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:54:16.757645+00:00
-- url     : https://prove2.me/submissions/48d63215-92a8-4ca3-9ec4-7810ef53a772

import Mathlib
import Definitions.hex_1c.hex_75.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SetIntegralAddRight
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceThetaFunctionVacuumConjugatePlace
import Definitions.hex_c0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralNeZeroOfCocompact
import Definitions.hex_e9.hex_8d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SmulMemConjHalf
import Theorems.hex_7c.hex_72.Thm_GlobalTheory_SplitLagrF_mul_mem_conjHalf
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_da.hex_39.Thm_GlobalTheory_SplitVacF_heisOF_add_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SplitLagrF
open GlobalTheory.SplitInvFormF GlobalTheory.WeilSchrodinger.DblTargetF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}
  {ψ : AddChar (AF F) ℂ}
namespace GlobalTheory.SplitLagrF
theorem _root_.solution (ν : Measure (WOF F E nS nT)) (𝓕 : Set (WOF F E nS nT)) {e : AEF F E} (he : IsSplitIdemF σ e)
    (f : WOF F E nS (nT + nT) → ℂ) {y b : WOF F E nS nT} (hy : y ∈ conjHalf σ e nS nT) (hb : b ∈ conjHalf σ e nS nT) :
    prof σ JS JT ξ₀ ψ ν 𝓕 (heisOF σ JS (dblG JT) ξ₀ ψ (aC F E nT * b) f) y = prof σ JS JT ξ₀ ψ ν 𝓕 f (y + b) := by
  unfold prof
  rw [Matrix.mul_add, GlobalTheory.SplitVacF.heisOF_add_half he (mul_mem_conjHalf _ hy) (mul_mem_conjHalf _ hb)]
end GlobalTheory.SplitLagrF
