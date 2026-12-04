-- Prove2me | solution 1 for GlobalTheory.SchrodTheta.HasTheta.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:26:40.814486+00:00
-- url     : https://prove2.me/submissions/f2ec0256-ea67-4615-8557-12cc0e212530

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_94.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraExtra
import Definitions.hex_72.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureSumZero
import Theorems.hex_8e.hex_a0.Thm_GlobalTheory_SchrodTheta_rho_smul
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.SchrodTheta
variable {F : Type} [Field F] [NumberField F]
variable {W : Type} [AddCommGroup W] [Module (AF F) W] {B : W → W → AF F} {κ : Type} [Fintype κ]
  (co : Darboux B κ) (ψ : AddChar (AF F) ℂ)
variable {co ψ}
namespace GlobalTheory.SchrodTheta
namespace HasTheta
theorem _root_.solution {Φ : (κ → AF F) → ℂ} {f : W → ℂ} (h : HasTheta co ψ Φ f) (c : ℂ) :
    HasTheta co ψ (c • Φ) (c • f) := fun x => by
  rw [rho_smul]
  exact (h x).mul_left c
end HasTheta
end GlobalTheory.SchrodTheta
