-- Prove2me | solution 1 for GlobalTheory.PerfdLat.PrismData.mem_Fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:37:35.109152+00:00
-- url     : https://prove2.me/submissions/4039daa1-e99c-4acc-9259-1a4a3c7bd121

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p}
namespace GlobalTheory.PerfdLat
namespace PrismData
theorem _root_.solution (G : PDivGroup p S.R) (m : D.Cov G) :
    m ∈ D.Fil G ↔ ∃ n, D.φ S G.dual m = frobenius (xi S.ε) • n := by
  rw [← D.lie_eq_zero_iff]
  refine ⟨fun h => ?_, fun h => (congrArg (lieMap _ G G.bidual.inv) h).trans (map_zero _)⟩
  have h1 := LinearMap.congr_fun (lieMap_comp G.bidual.inv G.bidual.hom) (D.lie S G.dual m)
  have h2 : lieMap _ G G.bidual.inv (D.lie S G.dual m) = 0 := h
  rwa [Iso.inv_hom_id, lieMap_id, LinearMap.id_apply, LinearMap.comp_apply, h2, map_zero] at h1
end PrismData
end GlobalTheory.PerfdLat
