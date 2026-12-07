-- Prove2me | solution 1 for GlobalTheory.StabLineLevi.proj_x
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:42:11.125487+00:00
-- url     : https://prove2.me/submissions/a6ab22da-2cfe-4d9a-8328-67b6f32ee223

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
import Theorems.hex_23.hex_52.Thm_GlobalTheory_StabLineLevi_iota_pi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix
variable {R : Type} [CommRing R] (c : R →+* R) {d k : ℕ}
variable {c}
variable {J : Matrix (Fin d) (Fin d) R} {ι : Matrix (Fin d) (Fin k) R} {π : Matrix (Fin k) (Fin d) R} {x y : Fin d → R}
variable (hD : vecMulVec x (J *ᵥ fun i => c (y i)) + ι * π - vecMulVec y (J *ᵥ fun i => c (x i)) = 1)
include hD
theorem solution (hπι : π * ι = 1) (hxx : x ⬝ᵥ (J *ᵥ fun i => c (x i)) = 0)
    (hxy : x ⬝ᵥ (J *ᵥ fun i => c (y i)) = 1) : π *ᵥ x = 0 := by
  have h : ι *ᵥ (π *ᵥ x) = 0 := by
    rw [mulVec_mulVec, iota_pi hD, add_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
      dotProduct_comm, hxy, dotProduct_comm, hxx]
    simp
  rw [← Matrix.one_mulVec (π *ᵥ x), ← hπι, ← mulVec_mulVec, h, mulVec_zero]
