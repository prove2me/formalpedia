-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogAlgPf.map_FF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:39:29.632481+00:00
-- url     : https://prove2.me/submissions/3f5b15c2-0631-4f81-8365-296bab436034

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
import Theorems.hex_17.hex_e9.Thm_GlobalTheory_CompanionTheory_LogAlgPf_map_Lg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogAlgPf
open Polynomial
variable {S : Type*} [CommRing S] [Algebra ℚ S]
namespace GlobalTheory.CompanionTheory.LogAlgPf
theorem _root_.solution {S' : Type*} [CommRing S'] [Algebra ℚ S'] (f : S →+* S') (N : ℕ) (x y : S) :
    f (FF N x y) = FF N (f x) (f y) := by
  unfold FF
  rw [map_sub, map_sub, map_Lg, map_Lg, map_Lg, map_add, map_add, map_mul]
end GlobalTheory.CompanionTheory.LogAlgPf
