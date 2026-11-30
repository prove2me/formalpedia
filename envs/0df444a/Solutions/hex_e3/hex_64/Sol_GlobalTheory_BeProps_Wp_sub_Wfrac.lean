-- Prove2me | solution 1 for GlobalTheory.BeProps.Wp_sub_Wfrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:24:20.797477+00:00
-- url     : https://prove2.me/submissions/c75927b3-dd0b-4222-be5a-4b5065761640

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.BeProps
open MvPowerSeries GlobalTheory.ThStr Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
namespace GlobalTheory.BeProps
theorem _root_.solution {w : ℂ_[l]} (hw : w ∈ Wp l) : w ∈ product_zeroth_first_parts.Wfrac l := by
  have h1 : (Subring.closure {ζ : ℂ_[l] | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n l ∧ ζ ^ n = 1} : Set ℂ_[l]) ⊆
      (Algebra.adjoin ℚ_[l] (product_zeroth_first_parts.rootsPrimeTo l) : Set ℂ_[l]) := by
    have : Subring.closure {ζ : ℂ_[l] | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n l ∧ ζ ^ n = 1} ≤
        (Algebra.adjoin ℚ_[l] (product_zeroth_first_parts.rootsPrimeTo l)).toSubring :=
      Subring.closure_le.2 (Algebra.subset_adjoin (R := ℚ_[l]) (s := product_zeroth_first_parts.rootsPrimeTo l))
    exact this
  have h2 := closure_mono h1 hw
  exact h2
end GlobalTheory.BeProps
