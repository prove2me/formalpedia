-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ofSecond_sub_single_98658a9c018f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:49.533841+00:00
-- url     : https://prove2.me/submissions/203e44fb-c400-4a8a-ad4c-caade70190ca

import Mathlib
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_73.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqBundle
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase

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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω]
variable (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
variable {y k₀ e}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {x : Fin (N + 1) → Ω} (Q' : IndefiniteRowSideFullHecke.Kleiman.LineBundle (S := S) x)
    {i : Fin (N + 1)} (h : x i ≠ 0) (z : Ω) :
    z ∈ (TranslateEq.ofSecond Q').sub (Kleiman.singleChart h) ↔ z ∈ Q'.lat i := by
  change z ∈ TranslateEq.subOf Q' (Kleiman.singleChart h) ↔ _
  rw [TranslateEq.subOf_eq Q' (Finset.mem_singleton_self i), ← TranslateEq.coe_latSub Q' h, Submodule.span_eq]
  rfl
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
