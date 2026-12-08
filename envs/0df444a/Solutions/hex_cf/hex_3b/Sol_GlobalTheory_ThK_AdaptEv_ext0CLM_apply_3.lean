-- Prove2me | solution 3 for GlobalTheory.ThK.AdaptEv.ext0CLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:48:00.548268+00:00
-- url     : https://prove2.me/submissions/b9c9d77a-d788-4288-afba-3389b06577d8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_f0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionPreservesAdelicSchwartz
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
theorem solution {κ ι κ₁ V : Type} [Fintype κ] [Fintype κ₁] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (eq : κ ≃ ι ⊕ κ₁) (a : κ₁ → V) : extendByZeroCLM eq a = ext0 eq a := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold extendByZeroCLM; try unfold ext0; first | rfl | simp_all | ring | omega | grind | aesop)
