-- Prove2me | solution 1 for GlobalTheory.PlaneProj.vmv_mul_vmv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T01:51:09.740289+00:00
-- url     : https://prove2.me/submissions/443c1373-1267-40b5-9a0a-74329743d734

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_39.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerLeviDecomposition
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.PlaneProj
open Matrix
variable {A : Type} [CommRing A] {m n k : Type} [Fintype m] [Fintype n] [Fintype k]

theorem solution (a : m → A) (b : n → A) (u : n → A) (w : k → A) :
    vecMulVec a b * vecMulVec u w = (b ⬝ᵥ u) • vecMulVec a w := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring
