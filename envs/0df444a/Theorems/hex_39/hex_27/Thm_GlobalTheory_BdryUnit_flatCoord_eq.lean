-- Prove2me | Theorems.hex_39.hex_27.Thm_GlobalTheory_BdryUnit_flatCoord_eq
-- name    : GlobalTheory.BdryUnit.flatCoord_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T18:03:07.672843+00:00
-- url     : https://prove2.me/theorems/392735a7-af80-5d02-9b68-44f6511a6860
-- title:
--   Bdry Unit: flat Coord eq
-- statement:
--   The Bdry Unit construction uses the flat Coord eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantLengthOfReadingHorizontalSection.lean#L116-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantLengthOfReadingHorizontalSection.lean#L116-L197

import Mathlib
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenBasisSameVec
import Definitions.hex_08.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesOnEqModel
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_fa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ModelBaseTrivModels
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantLengthOfReadingHorizontalSection
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BdryUnit
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix ComplexConjugate
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
open Classical

theorem GlobalTheory.BdryUnit.flatCoord_eq {p q r g : ℕ} (ε : Fin q ⊕ Fin p ≃ Fin r) (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E)
    (hG : ∀ a b, cc (G a b) = G b a) (ξ : E) (X : Matrix (Fin r) (Fin r) ℂ) (hX : X.det ≠ 0)
    (hΓ : ((gram τ G X).submatrix (ε ∘ Sum.inl) (ε ∘ Sum.inl)).det ≠ 0)
    {La : Type} [AddCommGroup La] [Module (𝓞 E) La] (φ : La →ₗ[𝓞 E] (Fin r → E))
    (hφ : Submodule.span E (Set.range φ) = ⊤) (ty : Fin g → E →+* ℂ) (P : La →+ (Fin g → ℂ))
    (hP : ∀ (α : 𝓞 E) a j, P (α • a) j = ty j α * P a j) (Hm : Matrix (Fin g) (Fin g) ℂ)
    (hH : ∀ a b, (hermForm Hm (P a) (P b)).im = ((Algebra.trace ℚ E (ξ * herm G (φ a) (φ b)) : ℚ) : ℝ))
    (jw : Fin q → Fin g) (jv : Fin p → Fin g)
    (hw : ∀ F : Fin g → ℂ, ∑ j, (if ty j = conjEmb τ then F j else 0) = ∑ b, F (jw b))
    (hv : ∀ F : Fin g → ℂ, ∑ j, (if ty j = τ then F j else 0) = ∑ b, F (jv b))
    (hPw : ∀ a b, P a (jw b) = hermC τ G (col X (ε (.inl b))) (Data.emb τ (φ a)))
    (hPv : ∀ a b, P a (jv b) = (X⁻¹ *ᵥ Data.emb τ (φ a)) (ε (.inr b))) (x : Fin q ⊕ Fin p → La) :
    GlobalTheory.IndefiniteRowSideFullHecke.FramedFlatCoordinates.flatCoord Hm (fun k => P (x k)) (fun b => Pi.single (jw b) 1) (fun k b => P (x k) (jv b)) =
      (-(Real.pi : ℂ) * (2 * Complex.I * conj (τ ξ))) ^ q *
        (Matrix.of fun k m => τ (φ (x k) (ε m))).det * X.det⁻¹ := by sorry
