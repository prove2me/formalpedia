-- Prove2me | solution 1 for GlobalTheory.PerfdLat.PrismData.nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:39:29.302186+00:00
-- url     : https://prove2.me/submissions/0b9ab894-2aa8-4571-8d22-a571fd450d18

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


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
namespace GlobalTheory.PerfdLat
namespace PrismData
theorem _root_.solution (h : PrismaticDieudonnePerfd) (p : ℕ) [Fact p.Prime] : Nonempty (PrismData p) := by
  obtain ⟨M, map, φ, lie, du, l, e, h1, h2, h3, h4, h5⟩ := h p
  exact ⟨⟨M, map, φ, lie, du, l, e, fun S G => (h1 S G).1, fun S G => (h1 S G).2.1, fun S G => (h1 S G).2.2.1,
    fun S G => (h1 S G).2.2.2.1, fun S G => (h1 S G).2.2.2.2.1, fun S G => (h1 S G).2.2.2.2.2.1,
    fun S G => (h1 S G).2.2.2.2.2.2.1, fun S G => (h1 S G).2.2.2.2.2.2.2.1, fun S G => (h1 S G).2.2.2.2.2.2.2.2, h2,
    fun S G H f m => (h3 S G H f m).1, fun S G H f m => (h3 S G H f m).2.1, fun S G H f m => (h3 S G H f m).2.2,
    fun S => (h4 S).1, fun S => (h4 S).2.1, fun S => (h4 S).2.2.1, fun S => (h4 S).2.2.2.1,
    fun S => (h4 S).2.2.2.2.1, fun S => (h4 S).2.2.2.2.2, h5⟩⟩
end PrismData
end GlobalTheory.PerfdLat
