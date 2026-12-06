-- Prove2me | solution 1 for GlobalTheory.UnipLine.pow_mulVec_fix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:25:02.657432+00:00
-- url     : https://prove2.me/submissions/7d6e4af3-e4d9-4dd0-8637-b057dfd54776

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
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
open GlobalTheory GlobalTheory.UnipLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem solution {g : UA σ J} {v : Fin n → AE F E} (h : mat g *ᵥ v = v) (k : ℕ) : mat (g ^ k) *ᵥ v = v := by
  induction k with
  | zero => simp [mat]
  | succ k ih =>
    rw [pow_succ', show mat (g * g ^ k) = mat g * mat (g ^ k) from rfl, ← Matrix.mulVec_mulVec, ih, h]
