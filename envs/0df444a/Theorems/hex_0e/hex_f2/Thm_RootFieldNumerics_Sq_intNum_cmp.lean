-- Prove2me | Theorems.hex_0e.hex_f2.Thm_RootFieldNumerics_Sq_intNum_cmp
-- name    : RootFieldNumerics.Sq.intNum_cmp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T03:12:09.351317+00:00
-- url     : https://prove2.me/theorems/0ef27a6a-cc7c-58b3-a0b0-346dda48ec08
-- title:
--   Sq: int Num cmp
-- statement:
--   The Sq construction uses the int Num cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/AevalEqZeroOfMem.lean#L146-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/AevalEqZeroOfMem.lean#L146-L164

import Definitions.hex_37.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDim
import Definitions.hex_c4.hex_a9.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushUnit
import Definitions.hex_56.hex_23.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushNumEq
import Definitions.hex_a2.hex_4b.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushMap
import Definitions.hex_3b.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraic
import Definitions.hex_da.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompat
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_45.hex_36.Def_Development_WeilBound_CoreStatements_FlagImmersions_AevalEqZeroOfMem
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Sq
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp SheetDecomposition
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CoordinateConeArithVar
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
variable {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
variable {L : Type} [Field L] [CharZero L]
open Classical

theorem RootFieldNumerics.Sq.intNum_cmp (hP : NumPull) {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)] (y : (Σ k, ι k) → Ω)
    {κ₁ : K₁ → K} {v₁ : (Σ k, ι₁ k) → Σ k, ι k} {κ₂ : K₂ → K} {v₂ : (Σ k, ι₂ k) → Σ k, ι k} (h₁ : IsBlockMap κ₁ v₁)
    (h₂ : IsBlockMap κ₂ v₂) {d : ℕ} (hy : IsArithVar (mCoordIdeal y) (d + 1))
    (e₁ : IntermediateField.relfinrank (blockFnField (y ∘ v₁)) (blockFnField y) ≠ 0)
    (e₂ : IntermediateField.relfinrank (blockFnField (y ∘ v₂)) (blockFnField y) ≠ 0) (a₁ : Fin d → K₁ → ℤ) (a₂ : Fin d → K₂ → ℤ)
    (h : ∀ j, ∃ f g, IsLineIso (mCoordIdeal y) (pullDeg κ₁ (a₁ j)) (pullDeg κ₂ (a₂ j)) f g) :
    (IntermediateField.relfinrank (blockFnField (y ∘ v₁)) (blockFnField y) : ℤ) *
        NumbersDVR.intNum ℚ ((mCoordIdeal (y ∘ v₁)).map (MvPolynomial.map (Int.castRingHom ℚ))) a₁ =
      (IntermediateField.relfinrank (blockFnField (y ∘ v₂)) (blockFnField y) : ℤ) *
        NumbersDVR.intNum ℚ ((mCoordIdeal (y ∘ v₂)).map (MvPolynomial.map (Int.castRingHom ℚ))) a₂ := by sorry
