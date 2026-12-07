-- Prove2me | solution 1 for UpperTheory.Dv.LagrForm.integrable_schr_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:52:33.048168+00:00
-- url     : https://prove2.me/submissions/ed7fdac6-48f1-4b14-a6b1-988f6fc32755

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_5d.hex_9f.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LagrForm
import Theorems.hex_1e.hex_4b.Thm_UpperTheory_Dv_LagrForm_schr_zero_mem
import Theorems.hex_83.hex_b3.Thm_UpperTheory_Dv_LagrForm_integrable_of_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Matrix Classical
open UpperTheory UpperTheory.Dv UpperTheory.Dv.LagrForm
variable {F : Type} [Field F] [NumberField F] {κ ι : Type} [Fintype κ] [Fintype ι]
namespace UpperTheory.Dv.LagrForm
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (u : ι → (κ → F) × (κ → F))
    (hu : LinearIndependent F (fun j => (u j).1))
    (μ : @Measure (ι → AF F) (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ)
    {φ : (κ → AF F) → ℂ} (hφ : φ ∈ schA F κ) :
    Integrable (fun x : ι → AF F => schr ψ (∑ j, x j • ((fun k => algebraMap F (AF F) ((u j).1 k)),
        (fun k => algebraMap F (AF F) ((u j).2 k)))) φ 0) μ :=
  integrable_of_mem (schr_zero_mem ψ hψ u hu hφ) μ hμ
end UpperTheory.Dv.LagrForm
