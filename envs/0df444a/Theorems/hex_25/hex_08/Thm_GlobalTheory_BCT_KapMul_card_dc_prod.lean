-- Prove2me | Theorems.hex_25.hex_08.Thm_GlobalTheory_BCT_KapMul_card_dc_prod
-- name    : GlobalTheory.BCT.KapMul.card_dc_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:23:28.197387+00:00
-- url     : https://prove2.me/theorems/25082b15-040d-5cfe-9b26-5c3da38889d7
-- title:
--   Kap Mul: card dc prod
-- statement:
--   The Kap Mul construction uses the card dc prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L16-L38

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
open Topology

theorem GlobalTheory.BCT.KapMul.card_dc_prod {A B T : Type} [Group A] [Group B] [Group T] (e : A × B ≃* T) (H₁ K₁ : Subgroup A)
    (H₂ K₂ : Subgroup B) (H K : Subgroup T) (hH : ∀ x y, e (x, y) ∈ H ↔ x ∈ H₁ ∧ y ∈ H₂)
    (hK : ∀ x y, e (x, y) ∈ K ↔ x ∈ K₁ ∧ y ∈ K₂) :
    Nat.card (DoubleCoset.Quotient (H : Set T) (K : Set T)) =
      Nat.card (DoubleCoset.Quotient (H₁ : Set A) (K₁ : Set A)) *
        Nat.card (DoubleCoset.Quotient (H₂ : Set B) (K₂ : Set B)) := by sorry
