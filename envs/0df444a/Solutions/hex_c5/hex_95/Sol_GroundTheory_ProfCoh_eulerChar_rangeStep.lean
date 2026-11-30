-- Prove2me | solution 1 for GroundTheory.ProfCoh.eulerChar_rangeStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:49:17.911133+00:00
-- url     : https://prove2.me/submissions/30738503-161b-474f-922f-c65552cc6d39

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
import Theorems.hex_9a.hex_bb.Thm_GroundTheory_ProfCoh_rangeStepComplex_shortExact
import Theorems.hex_bf.hex_68.Thm_GroundTheory_ProfCoh_eulerChar_shortExact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable {A : Rep.{u} k G} (T : Module.End k A) (hT : ∀ g : G, Commute T (A.ρ g))
  (D : Submodule k A) (hD : ∀ g : G, D ≤ D.comap (A.ρ g))
variable [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution [IsDiscreteRep A] [Finite A] {P : ℕ → Prop}
    (hPdvd : ∀ m n, m ∣ n → P n → P m) (hG : HasFiniteCohomology k G P) (hA : P (Nat.card A)) :
    eulerChar (Rep.subrepresentation A D hD) =
      eulerChar (Rep.subrepresentation A _ (inf_ker_le_comap T hT D hD)) *
        eulerChar (Rep.subrepresentation A _ (map_le_comap T hT D hD)) := by
  have hdvd : Nat.card D ∣ Nat.card A :=
    AddSubgroup.card_addSubgroup_dvd_card D.toAddSubgroup
  have key := eulerChar_shortExact hPdvd hG (rangeStepComplex_shortExact T hT D hD) (hPdvd _ _ hdvd hA)
  exact key
end GroundTheory.ProfCoh
