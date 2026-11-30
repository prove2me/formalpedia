-- Prove2me | Theorems.hex_23.hex_c7.Thm_Formalism_MainNotions_LeviCoordinates_bessel_map_transport_sigma
-- name    : Formalism.MainNotions.LeviCoordinates.bessel_map_transport_sigma
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:18:13.313271+00:00
-- url     : https://prove2.me/theorems/23c780e4-24c7-5e3a-a7da-c663d56be327
-- title:
--   Levi Coordinates: bessel map transport sigma
-- statement:
--   The Levi Coordinates construction uses the bessel map transport sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OrderedAtRanksOfPositionChange.lean#L100-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OrderedAtRanksOfPositionChange.lean#L100-L130

import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']

theorem Formalism.MainNotions.LeviCoordinates.bessel_map_transport_sigma (σ : CayleySignature.Mat k r → (H →L[ℂ] H)) (σ' : CayleySignature.Mat k r → (H' →L[ℂ] H')) (U : H ≃ₗᵢ[ℂ] H')
    (hU : ∀ g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∀ x, U (σ g x) = σ' g (U x))
    {Vp : Type} [NormedAddCommGroup Vp] [NormedSpace ℂ Vp] (z : Fin (2 * r + k + 1) → ℂ) (ψ : CayleySignature.Mat k r → ℂ)
    (π : CayleySignature.Mat k r → (Vp →L[ℂ] Vp)) (B : H → Vp) (N : ℕ)
    (hB : IsBesselMapSm z ψ σ π B) (hO : HasOrdLe k r N σ B) (hne : ∃ x ∈ smoothVecs (k := k) (r := r) σ, B x ≠ 0) :
    IsBesselMapSm z ψ σ' π (fun x' => B (U.symm x')) ∧ HasOrdLe k r N σ' (fun x' => B (U.symm x')) ∧
      ∃ x' ∈ smoothVecs (k := k) (r := r) σ', B (U.symm x') ≠ 0 := by sorry
