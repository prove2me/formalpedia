-- Prove2me | solution 1 for GlobalTheory.SplitLagrF.prof_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:57:23.04988+00:00
-- url     : https://prove2.me/submissions/0517e63f-d2c9-4b52-a8dd-ba6c0c122572

import Mathlib
import Definitions.hex_e9.hex_8d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SmulMemConjHalf
import Definitions.hex_b5.hex_ea.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsCompactOfFinite
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierUniquenessOfOpenSubgroup
import Definitions.hex_90.hex_55.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_IntegralCompAddEquiv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_95.hex_f9.Thm_GlobalTheory_HeisThetaF_isTopologicalRing_AEF
import Theorems.hex_7c.hex_72.Thm_GlobalTheory_SplitLagrF_mul_mem_conjHalf
import Theorems.hex_ea.hex_14.Thm_GlobalTheory_SplitLagrF_prof_heis_aC
import Theorems.hex_ea.hex_6f.Thm_GlobalTheory_SplitVacF_fin_of_mem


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
variable {B : Base F E}
namespace GlobalTheory.SplitLagrF
theorem _root_.solution (ν : Measure (WOF F E nS nT)) (𝓕 : Set (WOF F E nS nT)) {e : AEF F E} (he : IsSplitIdemF σ e)
    {f : WOF F E nS (nT + nT) → ℂ} (hf : IsThetaFunOF σ JS (dblG JT) ξ₀ B.ψ f) :
    ∃ U : AddSubgroup (conjHalf σ e nS nT), IsOpen (U : Set (conjHalf σ e nS nT)) ∧
      ∀ t : conjHalf σ e nS nT, ∀ l ∈ U, prof σ JS JT ξ₀ B.ψ ν 𝓕 f (t + l : conjHalf σ e nS nT) =
        prof σ JS JT ξ₀ B.ψ ν 𝓕 f t := by
  have := GlobalTheory.HeisThetaF.isTopologicalRing_AEF (F := F) (E := E)
  obtain ⟨U, hU, hUf⟩ := hf.level
  let m : conjHalf σ e nS nT →+ WOF F E nS (nT + nT) :=
    AddMonoidHom.mk' (fun y => aC F E nT * y.1) fun a b => Matrix.mul_add _ a.1 b.1
  have hm : Continuous m := continuous_const.matrix_mul continuous_subtype_val
  refine ⟨U.comap m, hU.preimage hm, fun t l hl => ?_⟩
  rw [AddSubgroup.coe_add, ← prof_heis_aC ν 𝓕 he f t.2 l.2,
    hUf (aC F E nT * l.1) hl (GlobalTheory.SplitVacF.fin_of_mem he (mul_mem_conjHalf _ l.2))]
end GlobalTheory.SplitLagrF
