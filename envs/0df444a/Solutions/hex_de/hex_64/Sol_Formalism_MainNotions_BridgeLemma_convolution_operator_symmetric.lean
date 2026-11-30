-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.convolution_operator_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:45:21.46036+00:00
-- url     : https://prove2.me/submissions/7ec351aa-4ee2-46a8-baab-b24b2594935f

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Theorems.hex_9a.hex_98.Thm_Formalism_MainNotions_BridgeLemma_inner_map_inv_eq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
open Formalism.MainNotions.PlaceDegreeData (phA IsOpIntA)
variable {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [CompleteSpace Hp]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution [μ.IsInvInvariant] (φ : G → ℂ) (hA : ∀ g, star (φ g⁻¹) = φ g) (π : G →* (Hp →L[ℂ] Hp))
    (hU : ∀ g x, ‖π g x‖ = ‖x‖) (P : Hp →L[ℂ] Hp) (hP : IsOpIntA μ π φ P) (x y : Hp) :
    ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  rw [hP.2 x y, ← inner_conj_symm (P x) y, hP.2 y x, ← integral_conj,
    ← integral_inv_eq_self (fun g => φ g * ⟪x, π g y⟫_ℂ) μ]
  congr 1
  funext g
  have h1 := hA g⁻¹
  rw [inv_inv] at h1
  rw [map_mul, inner_conj_symm, ← inner_map_inv_eq π hU g x y]
  show (starRingEnd ℂ) (φ g) * ⟪x, π g⁻¹ y⟫_ℂ = φ g⁻¹ * ⟪x, π g⁻¹ y⟫_ℂ
  rw [← h1, starRingEnd_apply]
end Formalism.MainNotions.BridgeLemma
