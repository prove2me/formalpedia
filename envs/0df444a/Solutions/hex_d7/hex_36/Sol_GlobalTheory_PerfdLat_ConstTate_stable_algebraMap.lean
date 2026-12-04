-- Prove2me | solution 1 for GlobalTheory.PerfdLat.ConstTate.stable_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:40:08.870809+00:00
-- url     : https://prove2.me/submissions/805806b4-e768-40d9-9a29-c44f4669a775

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Theorems.hex_98.hex_ec.Thm_GlobalTheory_PerfdLat_ConstTate_stable_iff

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
open GlobalTheory.PerfdLat.ConstTate
variable {ε : (PDivGroup.mu p O).Tate} {G : PDivGroup p O}
variable (c : ConstTate ε G)
namespace GlobalTheory.PerfdLat.ConstTate
theorem _root_.solution (a : ℤ_[p]) : c.Stable (algebraMap _ _ a) (algebraMap _ _ a) :=
  (c.stable_iff _ _).2 fun x => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      map_smul c.toTate]
    exact LinearMap.congr_fun (map_smul (tateMap G G O) a (𝟙 G)) _
end GlobalTheory.PerfdLat.ConstTate
