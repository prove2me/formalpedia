-- Prove2me | solution 1 for GlobalTheory.T.local_fourier_schrodinger_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:52:44.443114+00:00
-- url     : https://prove2.me/submissions/8ddb44a6-a6e8-482a-9b23-b2072d907afd

import Mathlib
import Definitions.hex_dd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierSchrodingerIntertwine
import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_a1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierSchrodingerIntertwineStatement
import Theorems.hex_59.hex_45.Thm_GlobalTheory_WeylFour_schr_fourV_loc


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (v : Pl F) (κ : Type) [Fintype κ]
    (w : (κ → Fv F v) × (κ → Fv F v)) (φ : (κ → Fv F v) → ℂ),
    fourV ψ v (schr (GlobalTheory.LatVac.psiAt ψ v) w φ) = schr (GlobalTheory.LatVac.psiAt ψ v) (w.2, -w.1) (fourV ψ v φ) := by
  first | exact @GlobalTheory.WeylFour.schr_fourV_loc | exact GlobalTheory.WeylFour.schr_fourV_loc | (intros; apply GlobalTheory.WeylFour.schr_fourV_loc <;> assumption)
end _root_.GlobalTheory.T
