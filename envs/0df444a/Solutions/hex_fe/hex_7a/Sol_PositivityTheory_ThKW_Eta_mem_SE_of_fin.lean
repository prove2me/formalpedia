-- Prove2me | solution 1 for PositivityTheory.ThKW.Eta.mem_SE_of_fin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:15:07.50219+00:00
-- url     : https://prove2.me/submissions/ab36aaa4-30be-4a0c-b8c5-051e80147f3b

import Mathlib
import Definitions.hex_17.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_EtaDef
import Definitions.hex_72.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterExtendingBaseCharacte
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInf
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinity
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_24.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldCompletionTensorOfIsInertAtStatement
import Definitions.hex_67.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInertStatement
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_20.hex_ad.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MemSEOfFin
import Theorems.hex_b8.hex_33.Thm_GlobalTheory_HeckeExtend_AtInf_mem_CE_of_atInf
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_SplitDetCharF_adele_tensor_ext
import Theorems.hex_cc.hex_f8.Thm_PositivityTheory_ThKW_Eta_fin_j
import Theorems.hex_e3.hex_be.Thm_PositivityTheory_ThKW_Eta_inf_j
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
namespace GlobalTheory.HeckeExtend
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.HeckeExtend
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Formalism.IndefR.LiftF
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.AtInf GlobalTheory.SplitDetCharF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Eta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {z : AF F ⊗[F] E} (hz : finPartF F E z ∈ intAEF F E) : z ∈ SE F E := by
  have h1 : ∀ y ∈ intAEF F E, ∃ s ∈ SE F E, finPartF F E s = y := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem g hg =>
      obtain ⟨a, ha, x, rfl⟩ := hg
      refine ⟨_, AddSubgroup.subset_closure ⟨pairA F 0 a, ⟨a, ha, by rw [one_smul]; rfl⟩, x, rfl⟩, ?_⟩
      rw [map_mul, fin_j]
      show (a ⊗ₜ[F] (1 : E)) * ((1 : Af F) ⊗ₜ[F] (x : E)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, h1, rfl⟩ := hx
      obtain ⟨t, h2, rfl⟩ := hy
      exact ⟨s + t, add_mem h1 h2, map_add _ _ _⟩
    | neg x _ hx =>
      obtain ⟨s, h1, rfl⟩ := hx
      exact ⟨-s, neg_mem h1, map_neg _ _⟩
  obtain ⟨s, hs, e⟩ := h1 _ hz
  have h2 : At (evI F) (z - s) := by
    intro u hu
    have hu1 : u.1 = 0 := (map_eq_zero_iff _ (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective).1 hu
    rw [Algebra.smul_def]
    refine adele_tensor_ext _ ?_ ?_
    · rw [map_mul, inf_j, hu1, TensorProduct.zero_tmul, zero_mul]
    · rw [map_mul, map_sub, e, sub_self, mul_zero]
  obtain ⟨t, ht, e2⟩ := mem_CE.1 (mem_CE_of_atInf F E 1 one_pos _ h2)
  rw [one_smul] at e2
  rw [← sub_add_cancel z s, ← e2]
  exact add_mem ht hs
