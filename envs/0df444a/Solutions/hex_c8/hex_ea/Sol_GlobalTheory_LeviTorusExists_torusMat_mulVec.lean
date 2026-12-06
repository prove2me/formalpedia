-- Prove2me | solution 1 for GlobalTheory.LeviTorusExists.torusMat_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:01:38.692346+00:00
-- url     : https://prove2.me/submissions/259eb906-cf98-4bab-b008-2200547fc3c5

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Theorems.hex_70.hex_d9.Thm_GlobalTheory_LeviTorusExists_vecMulVec_mulVec_eq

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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviTorusExists
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}
variable {c : R →+* R} {j : Matrix (Fin d) (Fin d) R}
theorem solution (x y : Fin d → R) (t s : R) (v : Fin d → R) :
    torusMat c j x y t s *ᵥ v = v + ((t - 1) * sesq c j v y) • x + ((1 - s) * sesq c j v x) • y := by
  simp only [torusMat, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec_eq, sesq, smul_smul]
