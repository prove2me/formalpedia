-- Prove2me | solution 1 for GlobalTheory.ScalarColsMinor.det_bord_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:00:38.690043+00:00
-- url     : https://prove2.me/submissions/85a198fe-cc94-453b-b929-fd18cbcaf42c

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AntisymProdEqSumQuantumMinor
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.ScalarColsMinor
namespace GlobalTheory.ScalarColsMinor
theorem _root_.solution {p m : ℕ} (Λ : Matrix (Fin (p + m)) (Fin p) ℂ) (N : Matrix (Fin p) (Fin p) ℂ)
    (c : Fin m → Fin (p + m)) : (bord (Λ * N) c).det = N.det * (bord Λ c).det := by
  have h : bord (Λ * N) c = bord Λ c * (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks N 0 0 (1 : Matrix (Fin m) (Fin m) ℂ))) := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp [bord, Matrix.mul_apply]
    · simp [bord, Matrix.one_apply]
  rw [h, Matrix.det_mul, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    mul_comm]
end GlobalTheory.ScalarColsMinor
