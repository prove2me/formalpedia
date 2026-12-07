-- Prove2me | solution 1 for GlobalTheory.FinLatF.symplOHF_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:27:50.659915+00:00
-- url     : https://prove2.me/submissions/00b80549-a2fd-48f7-ac5a-618045e88c02

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_61.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCMRealLineAddNoPhase
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Theorems.hex_98.hex_32.Thm_GlobalTheory_FinLatF_symplOF_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
open GlobalTheory GlobalTheory.FinLatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}
variable {σ : E →ₐ[F] E} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
variable {ξ₀ : E} {ψ : AddChar (AF F) ℂ}
variable (σ JS JT)
namespace GlobalTheory.FinLatF
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (ξ₀ : E) (a : AEF F E) (x y : WOF F E nS nT) :
    symplOHF σ JS JT ξ₀ (a • x) y = symplOHF σ JS JT ξ₀ x (cAF σ a • y) := by
  unfold symplOHF
  rw [symplOF_smul σ JS JT hσ]
end GlobalTheory.FinLatF
