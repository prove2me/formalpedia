-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_between_eed39202e4e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:14:03.686955+00:00
-- url     : https://prove2.me/submissions/1a7a49f0-a7cd-47e1-9267-e4f1975bd975

import Mathlib
import Definitions.hex_2a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTer
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Theorems.hex_b3.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_a2be6766052d
import Theorems.hex_4d.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_graphRing_c35bfa382e4a
import Theorems.hex_aa.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_30817d1e8ae3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {i : Fin (N + 1)} (hi : x i ≠ 0) (n : ℤ) (s : Fin m → Ω) (w : Fin m → Ω)
    (hw : ∀ a b, x i ^ (-n) * s a * w b ∈ chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i))
    {j : Fin m} (hj : s j ≠ 0) (b : Fin m) :
    chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i) ≤ graphRing S x s i j ∧
      graphRing S x s i j ≤ powMulMem _ _ (hw j b) := by
  have hA := chartRingOver_oneBlock (S := S) x (fun _ => i) hi
  refine ⟨?_, ?_⟩
  · rw [hA]; exact chartRing_le_graphRing x s hi j
  · refine graphRing_le x s hi j _ (fun a ha => ⟨0, ?_⟩) fun c => ⟨1, ?_⟩
    · rw [pow_zero, one_mul, hA]; exact ha
    · have : (x i ^ (-n) * s j * w b) ^ 1 * (s c / s j) = x i ^ (-n) * s c * w b := by
        field_simp
      rw [this]
      exact hw c b
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
