-- Prove2me | solution 1 for GroundTheory.GroupCoh.tateTheoremIso_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:02.232094+00:00
-- url     : https://prove2.me/submissions/3a6863d4-8568-444a-b455-d003d4a60609

import Mathlib
import Definitions.hex_e5.hex_9d.Def_GroundTheory_TateCohomology_TateTheorem
import Definitions.hex_19.hex_79.Def_GroundTheory_TateCohomology_TateCupUnit
import Definitions.hex_d9.hex_0b.Def_GroundTheory_TateCohomology_TateCup
import Theorems.hex_e2.hex_98.Thm_GroundTheory_GroupCoh_tateCup_eqToHom_left
import Theorems.hex_c4.hex_92.Thm_GroundTheory_GroupCoh_eqToHom_tateMap_apply
import Theorems.hex_82.hex_e1.Thm_P2M_GroundTheory_GroupCoh_tateTheorem_____tateOne_121fc495f4e2
import Theorems.hex_ba.hex_e1.Thm_GroundTheory_GroupCoh_leftUnitor_tateCup_tateOne
import Theorems.hex_2f.hex_5e.Thm_GroundTheory_GroupCoh_shortExact_tensorRight_unit
import Theorems.hex_28.hex_37.Thm_P2M_GroundTheory_GroupCoh___rightUnitor_apply_951bf88f41bf
import Theorems.hex_02.hex_49.Thm_P2M_GroundTheory_GroupCoh_tateCup___left_7b2ba62b5fc0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory Limits Rep
open GroundTheory GroundTheory.GroupCoh
variable {G : Type} [Group G] [Fintype G] (M : Rep ℤ G) (u : groupCohomology M 2)
  (S : Subgroup G) [Fintype S]
variable (h1 : ∀ S : Subgroup G, IsZero (groupCohomology (res S.subtype M) 1))
  (h2 : ∀ S : Subgroup G,
    addOrderOf (groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u) = Nat.card S)
  (h3 : ∀ (S : Subgroup G) (y : groupCohomology (res S.subtype M) 2),
    ∃ m : ℤ, y = m • groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u)
include h1 h2 h3
set_option maxHeartbeats 1600000
namespace GroundTheory.GroupCoh
theorem _root_.solution (n : ℤ) (x : tateCohomology (Rep.trivial ℤ S ℤ) n) :
    (tateTheoremIso M u h1 h2 h3 S n).hom.hom x =
      ((tateCohomologyFunctor (n + 2)).map (ρ_ (res S.subtype M)).hom).hom
        (tateCup 2 n (res S.subtype M) (Rep.trivial ℤ S ℤ) (n + 2) (add_comm 2 n)
          (tateResClass M u S) x) := by
  have hE1 := augTrivSES_res_shortExact ℤ S.subtype
  have hE2 := (shortExact_res S.subtype).2 (splittingSES_shortExact M u)
  have hE1R := shortExact_tensorRight_unit hE1
  have hE2R := shortExact_tensorRight_unit hE2
  have hx : ((tateCohomologyFunctor n).map (ρ_ (𝟙_ (Rep ℤ S))).hom).hom
      (tateCup 0 n (𝟙_ (Rep ℤ S)) (𝟙_ (Rep ℤ S)) n (zero_add n) (tateOne ℤ S) x) = x := by
    rw [← unitors_equal]
    exact leftUnitor_tateCup_tateOne n _ x
  have s1 : (TateCohomology.δ hE1 n).hom x =
      ((tateCohomologyFunctor (n + 1)).map (ρ_ (res S.subtype (augIdeal ℤ G))).hom).hom
        (tateCup (0 + 1) n (res S.subtype (augIdeal ℤ G)) (𝟙_ (Rep ℤ S)) (n + 1) (by omega)
          ((TateCohomology.δ hE1 0).hom (tateOne ℤ S)) x) :=
    (congrArg (TateCohomology.δ hE1 n).hom hx.symm).trans ((δ_rightUnitor_apply hE1 hE1R n _).trans
      (congrArg _ (tateCup_δ_left hE1 (𝟙_ (Rep ℤ S)) hE1R 0 n n (zero_add n) (tateOne ℤ S) x)))
  have s2 : (TateCohomology.δ hE2 (n + 1)).hom
      (((tateCohomologyFunctor (n + 1)).map (ρ_ (res S.subtype (augIdeal ℤ G))).hom).hom
        (tateCup (0 + 1) n (res S.subtype (augIdeal ℤ G)) (𝟙_ (Rep ℤ S)) (n + 1) (by omega)
          ((TateCohomology.δ hE1 0).hom (tateOne ℤ S)) x)) =
      ((tateCohomologyFunctor (n + 1 + 1)).map (ρ_ (res S.subtype M)).hom).hom
        (tateCup (0 + 1 + 1) n (res S.subtype M) (𝟙_ (Rep ℤ S)) (n + 1 + 1) (by omega)
          ((TateCohomology.δ hE2 (0 + 1)).hom ((TateCohomology.δ hE1 0).hom (tateOne ℤ S))) x) :=
    (δ_rightUnitor_apply hE2 hE2R (n + 1) _).trans
      (congrArg _ (tateCup_δ_left hE2 (𝟙_ (Rep ℤ S)) hE2R (0 + 1) n (n + 1) (by omega) _ x))
  have hT : (tateTheoremIso M u h1 h2 h3 S n).hom.hom x =
      (eqToHom (congrArg (tateCohomology (res S.subtype M)) (show n + 1 + 1 = n + 2 by ring))).hom
        ((TateCohomology.δ hE2 (n + 1)).hom ((TateCohomology.δ hE1 n).hom x)) := rfl
  rw [hT, s1, s2]
  refine (eqToHom_tateMap_apply (ρ_ (res S.subtype M)).hom (show n + 1 + 1 = n + 2 by ring) _).trans ?_
  refine congrArg _ ((tateCup_eqToHom_left (show (0 : ℤ) + 1 + 1 = 2 by norm_num)
    (show n + 1 + 1 = n + 2 by ring) _ (add_comm 2 n) _ x).trans ?_)
  exact congrArg (fun t => tateCup 2 n (res S.subtype M) (Rep.trivial ℤ S ℤ) (n + 2) (add_comm 2 n) t x)
    (tateTheorem_δ_δ_tateOne M u S h1 h2 h3)
end GroundTheory.GroupCoh
