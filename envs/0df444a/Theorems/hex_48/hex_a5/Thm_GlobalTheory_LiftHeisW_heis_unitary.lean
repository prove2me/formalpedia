-- Prove2me | Theorems.hex_48.hex_a5.Thm_GlobalTheory_LiftHeisW_heis_unitary
-- name    : GlobalTheory.LiftHeisW.heis_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:33:43.167474+00:00
-- url     : https://prove2.me/theorems/48a5d72b-8223-5c12-b570-9136c50b99e6
-- title:
--   Lift Heis W: heis unitary
-- statement:
--   The Lift Heis W construction uses the heis unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergTranslateExists.lean#L15-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergTranslateExists.lean#L15-L40

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisGramEqStatement
import Definitions.hex_e0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetAdaptedBasisStatement
import Definitions.hex_2c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergTranslateExists
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.LiftHeisW
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.LiftHeisW.heis_unitary [CharZero E] (σ : E →ₐ[F] E) (hσ : ∀ e, σ (σ e) = e) {m : ℕ} (J₁ : Matrix (Fin m) (Fin m) E)
    (hJ : ∀ i j, σ (J₁ j i) = -J₁ i j) (w : Fin m → E) :
    (Heisenberg₂ (fun k => -∑ j, J₁ k j * σ (w j)) w (-(2 : E)⁻¹ * ∑ j, ∑ k, w j * J₁ j k * σ (w k)))ᵀ * gI J₁ *
      (Heisenberg₂ (fun k => -∑ j, J₁ k j * σ (w j)) w (-(2 : E)⁻¹ * ∑ j, ∑ k, w j * J₁ j k * σ (w k))).map σ = gI J₁ := by sorry
