-- Prove2me | solution 1 for P2M_GlobalTheory_Mean4O_InhabCalc_int_congr___8f20d032782d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:39:21.101515+00:00
-- url     : https://prove2.me/submissions/694bfab3-3dc8-4227-9a1d-08c45a2e423b

import Mathlib
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_AnalyticForms_LeviForms_Energy
import Definitions.hex_a9.hex_bc.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProdProofB
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InhabCalc
variable {e : ℕ} (M : Man e)
variable {I : Type} [Fintype I] (P : I → M.Pot)
variable (hP : ∀ i σ, IsPotential (M.A σ) (P i σ))
namespace GlobalTheory.Mean4O.InhabCalc
theorem _root_.solution {Q' Q : Fin e → M.Pot} (h : ∀ i σ, (Q' i σ).φ = (Q i σ).φ) (u : M.Fun) :
    M.int Q' u = M.int Q u :=
  congrArg (M.κ * ·) (Finset.sum_congr rfl fun σ _ => mInt_congr_φ (M.A σ) (fun i => h i σ) (u σ))
end GlobalTheory.Mean4O.InhabCalc
