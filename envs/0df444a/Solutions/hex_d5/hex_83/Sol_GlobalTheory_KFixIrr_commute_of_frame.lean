-- Prove2me | solution 1 for GlobalTheory.KFixIrr.commute_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:15:54.352223+00:00
-- url     : https://prove2.me/submissions/05e62846-becf-4128-9938-a0290dbae77d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
import Definitions.hex_ef.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFinitePiTensorSumOfFactorOperators
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_75.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceStableArchimedeanMaximalCompa
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_af.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanPolynomialTensorCharacter
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.RealLift Formalism.BasicNotions.TH
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KFixIrr
namespace GlobalTheory.KFixIrr
theorem _root_.solution {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {g θ : Matrix (Fin n) (Fin n) ℂ}
    {A : Matrix (Fin n) ι ℂ} {A' : Matrix ι (Fin n) ℂ} {e j : Matrix ι ι ℂ} (hA : A * A' = 1) (hg : g * A = A * e)
    (hθ : θ * A = A * j) (hej : Commute e j) : Commute g θ := by
  have h1 : g * θ * A = θ * g * A := by
    calc g * θ * A = g * A * j := by rw [Matrix.mul_assoc, hθ, ← Matrix.mul_assoc]
      _ = A * (e * j) := by rw [hg, Matrix.mul_assoc]
      _ = A * j * e := by rw [hej.eq, ← Matrix.mul_assoc]
      _ = θ * g * A := by rw [← hθ, Matrix.mul_assoc, ← hg, ← Matrix.mul_assoc]
  show g * θ = θ * g
  calc g * θ = g * θ * (A * A') := by rw [hA, Matrix.mul_one]
    _ = θ * g * (A * A') := by rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    _ = θ * g := by rw [hA, Matrix.mul_one]
end GlobalTheory.KFixIrr
