-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.RatCentral.gam_map_unitary
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:16:17.294478+00:00
-- url     : https://prove2.me/submissions/76a6d0d3-93ea-4925-b290-a9ee5856fdae

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate
import Theorems.hex_4a.hex_05.Thm_GlobalTheory_ThK_UnipDom_RatCentral_cA_inclR
import Theorems.hex_a6.hex_bd.Thm_GlobalTheory_ThK_UnipDom_RatCentral_gam_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : ∀ i j, σ (J j i) = -J i j) {x : Fin n → E} (hxx : form σ J x x = 0) (q : F) :
    Matrix.GeneralLinearGroup.map (inclR (F := F) (E := E) (AF F)) (gamGL σ J x hxx (algebraMap F E q)) ∈
      UG (cA σ) (incM F J) := by
  show ((gam σ J x (algebraMap F E q)).map (inclR (F := F) (AF F)))ᵀ * incM F J *
      ((gam σ J x (algebraMap F E q)).map (inclR (F := F) (AF F))).map (cA σ) = incM F J
  have hc : (cA σ) ∘ (inclR (F := F) (E := E) (AF F)) = (inclR (F := F) (AF F)) ∘ σ := funext (cA_inclR σ)
  rw [Matrix.map_map, hc, ← Matrix.map_map, ← Matrix.transpose_map, incM, ← Matrix.map_mul, ← Matrix.map_mul,
    gam_unitary hσ hJ hxx q]
