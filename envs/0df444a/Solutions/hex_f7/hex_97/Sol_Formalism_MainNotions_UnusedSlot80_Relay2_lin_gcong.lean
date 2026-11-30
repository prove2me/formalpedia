-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.lin_gcong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:12:06.092819+00:00
-- url     : https://prove2.me/submissions/9cc397fe-ef0d-435e-9bae-f6873fa6441a

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution (L : A) (K k₁ k₂ k₁' k₂' σ : ℕ) (τ τ' p₁ p₂ : M) :
    L ^ (K + k₁' + k₂' + k₁ + k₂) • (τ - τ') =
      L ^ (K + k₂' + k₂) • (L ^ k₁' • (L ^ k₁ • τ - L ^ σ • p₁)) +
        L ^ (k₁' + k₂' + σ) • (L ^ K • (L ^ k₂ • p₁ - L ^ k₁ • p₂)) -
        L ^ (K + k₁' + k₁) • (L ^ k₂' • (L ^ k₂ • τ' - L ^ σ • p₂)) := by
  module
end Formalism.MainNotions.UnusedSlot80.Relay2
