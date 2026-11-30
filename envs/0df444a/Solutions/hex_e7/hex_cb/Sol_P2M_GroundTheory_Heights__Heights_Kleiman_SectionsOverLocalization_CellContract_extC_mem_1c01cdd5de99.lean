-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_extC_mem_1c01cdd5de99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:54:39.946728+00:00
-- url     : https://prove2.me/submissions/65c9bd0a-9520-4958-a24d-20879078f912

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem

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
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω]
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
variable (S : Type) [CommRing S] [Algebra S Ω]
omit [LinearOrder K] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
theorem _root_.solution {m : ℕ} {G : (∀ k, Finset (ι k)) → Submodule S Ω} {s : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι m → Ω}
    (hs : s ∈ cellCOf S G m) (J : ∀ k, Finset (ι k)) : extC m s J ∈ G J := by
  unfold extC
  split_ifs with h
  · exact (Submodule.mem_pi.1 hs) ⟨J, h⟩ (Set.mem_univ _)
  · exact zero_mem _
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
