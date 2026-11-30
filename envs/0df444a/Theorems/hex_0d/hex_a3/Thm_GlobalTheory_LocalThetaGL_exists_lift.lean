-- Prove2me | Theorems.hex_0d.hex_a3.Thm_GlobalTheory_LocalThetaGL_exists_lift
-- name    : GlobalTheory.LocalThetaGL.exists_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:47:15.472604+00:00
-- url     : https://prove2.me/theorems/0da35c59-06c6-5489-8e2c-23568fe95a70
-- title:
--   Local Theta GL: exists lift
-- statement:
--   The Local Theta GL construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InvTransposeInvTranspose.lean#L87-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InvTransposeInvTranspose.lean#L87-L154

import Mathlib
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilTensorLiftConclusion
import Definitions.hex_4d.hex_2c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BoundaryVanishingPullback
import Definitions.hex_25.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_OpenClosedSequences
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_f5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantCosetInd
import Definitions.hex_fc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmIndCoinvariants
import Definitions.hex_64.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DeterminedOnOpenStratum
import Definitions.hex_d1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InvTransposeInvTranspose
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.OpTrace Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalThetaGL
variable {H V W U Y Γ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Y] [Module ℂ Y] {P : Subgroup H}

theorem GlobalTheory.LocalThetaGL.exists_lift [T2Space H] {K : Subgroup H} (hP : IsClosed (P : Set H)) (hK : IsCompact (K : Set H))
    (hPK : ∀ g : H, ∃ p ∈ P, ∃ x ∈ K, g = p * x)
    (hb : ∀ U ∈ nhds (1 : H), ∃ J : Subgroup H, IsOpen (J : Set H) ∧ (J : Set H) ⊆ U ∧ J ≤ K ∧
      ∀ x ∈ K, ∀ j ∈ J, x * j * x⁻¹ ∈ J)
    {σ : Representation ℂ P W} (hσ : IsSmooth σ) {ρ : Representation ℂ P U}
    (R : Γ → V →ₗ[ℂ] V) (S : Γ → σ.IntertwiningMap σ) (A : V →ₗ[ℂ] σ.IntertwiningMap ρ)
    (hs : ∀ u, ∃ v w, A v w = u)
    (hu : ∀ (Z : Type) [AddCommGroup Z] [Module ℂ Z] (B : W →ₗ[ℂ] V →ₗ[ℂ] Z),
      (∀ γ w v, B (S γ w) (R γ v) = B w v) → ∃ B₀ : U →ₗ[ℂ] Z, ∀ w v, B w v = B₀ (A v w))
    {π' : Representation ℂ H Y} (B : V →ₗ[ℂ] (smInd P σ).IntertwiningMap π')
    (hB : ∀ γ v f, B (R γ v) (smIndMap (S γ) f) = B v f) :
    ∃ T : (smInd P ρ).IntertwiningMap π', ∀ v f, T (smIndMap (A v) f) = B v f := by sorry
