-- Prove2me | solution 1 for GlobalTheory.VacuumO.lineAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:56:03.777698+00:00
-- url     : https://prove2.me/submissions/46935d2c-ccb4-4668-ba79-7c90eb67fa2d

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_46.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousBicharacterWeilSetupStatement
import Definitions.hex_50.hex_85.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealPlaceSymplecticFormPositiveComplexStruStatement
import Definitions.hex_e3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuousStatement
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelicStatement
import Definitions.hex_03.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteRationalPointsCompletedLatticeStatement
import Definitions.hex_1a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLatticeStatement
import Definitions.hex_95.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompactStatement
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_FockCompare_Chart_pi_iota
import Theorems.hex_c0.hex_ea.Thm_GlobalTheory_FockCompare_Chart_real_ext
import Theorems.hex_09.hex_8e.Thm_GlobalTheory_FockCompare_Chart_real_iota
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_93.hex_43.Thm_GlobalTheory_RealLineAt_lineAt_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacuumO
open GlobalTheory.FockCompare
variable {D : D7}
namespace GlobalTheory.VacuumO
theorem _root_.solution {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} (hσ : Chart θ σ) (S T : HSp D) (τ : D.what₂.Tau)
    (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) (v : RW T S) (h1 : v τ = z) (h2 : ∀ τ', τ' ≠ τ → v τ' = 0) (t : ℝ) :
    lineAt θ τ z t = iotaW σ T S (t • v) := by
  have hL : IsLineAt θ τ z (lineAt θ τ z) :=
    Classical.epsilon_spec (GlobalTheory.RealLineAt.lineAt_exists D θ hσ.inf _ _ τ z)
  refine hσ.real_ext (V := T) (W := S) (hL.2.1 t) (hσ.real_iota T S _) ?_
  rw [hσ.pi_iota]
  funext τ'
  refine (hL.2.2 t τ').trans ?_
  by_cases h : τ' = τ
  · rw [if_pos h, h, Pi.smul_apply, h1]
    funext i j
    exact (Complex.real_smul).symm
  · rw [if_neg h, Pi.smul_apply, h2 τ' h, smul_zero]
    rfl
end GlobalTheory.VacuumO
