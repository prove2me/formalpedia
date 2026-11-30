-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.Iint_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:53:45.959234+00:00
-- url     : https://prove2.me/submissions/aaa2d82c-904f-4cf3-8ab9-854ee43b465e

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Theorems.hex_12.hex_91.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inner_left
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure G} {ρ : G → (H →L[ℂ] H)}
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution [μ.IsMulLeftInvariant] (h : SqRep μ ρ) (a : G) (v w v' w' : H) :
    Iint μ ρ v (ρ a w) v' (ρ a w') = Iint μ ρ v w v' w' := by
  unfold Iint
  have e : ∀ g, ⟪ρ a w, ρ g v⟫_ℂ * star ⟪ρ a w', ρ g v'⟫_ℂ
      = ⟪w, ρ (a⁻¹ * g) v⟫_ℂ * star ⟪w', ρ (a⁻¹ * g) v'⟫_ℂ := by
    intro g
    rw [h.inner_left a w, h.inner_left a w', h.mul] <;> rfl
  simp_rw [e]
  first
  | exact integral_mul_left_eq_self (fun g => ⟪w, ρ g v⟫_ℂ * star ⟪w', ρ g v'⟫_ℂ) a⁻¹
  | exact integral_mul_left_eq_self (μ := μ) (fun g => ⟪w, ρ g v⟫_ℂ * star ⟪w', ρ g v'⟫_ℂ) a⁻¹
end Formalism.MainNotions.BridgeCSchur
