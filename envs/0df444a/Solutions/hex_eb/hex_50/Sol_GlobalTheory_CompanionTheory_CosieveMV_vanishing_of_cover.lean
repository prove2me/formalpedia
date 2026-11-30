-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveMV.vanishing_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:26.393138+00:00
-- url     : https://prove2.me/submissions/cffa68b8-d988-416e-8655-bbff6152fc18

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Theorems.hex_79.hex_2f.Thm_GlobalTheory_CompanionTheory_CosieveMV_van_of_subsingleton
import Theorems.hex_c8.hex_30.Thm_GlobalTheory_CompanionTheory_CosieveMV_cosieve_capS
import Theorems.hex_5c.hex_44.Thm_GlobalTheory_CompanionTheory_CosieveMV_van_Wc
import Theorems.hex_79.hex_04.Thm_GlobalTheory_CompanionTheory_CosieveMV_subsingleton_of_van

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveMV
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
variable {F}
namespace GlobalTheory.CompanionTheory.CosieveMV
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) {ι : Type} [Fintype ι]
    (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) (hc : ∀ T, ∃ α, U α T) (s : ℕ),
    ((∀ S : Finset ι, S.Nonempty → ∀ j < s, Subsingleton (HU F (capS U S) j)) → ∀ j < s, Subsingleton (CH.H F j)) ∧
    ((∀ S : Finset ι, S.Nonempty → ∀ j, Subsingleton (HU F (capS U S) j)) → ∀ j, Subsingleton (CH.H F j)) ∧
    ((∀ S : Finset ι, S.Nonempty → ∀ j > s, Subsingleton (HU F (capS U S) j)) →
      ∀ j, s + Fintype.card ι ≤ j → Subsingleton (CH.H F j)) := by
  intro R _ C _ F ι _ U hU hc s
  classical
  have key : ∀ (D : ℕ → ℕ → Prop) (E : ℕ → Prop),
      (∀ n j, D (n + 1) j → D n j ∧ E j ∧ ∀ i, j = i + 1 → D n i) →
      (∀ S : Finset ι, S.Nonempty → ∀ j, E j → Subsingleton (HU F (capS U S) j)) →
      ∀ j, D (Fintype.card ι) j → Subsingleton (CrystallineSemistableComparison.CH.H F j) := by
    intro D E hD h j hj
    refine subsingleton_of_van (W := Wc U Finset.univ ∅) (fun T => ?_)
      (van_Wc hU D E hD (fun S hS j hE => van_of_subsingleton (cosieve_capS hU S) j (h S hS j hE))
        Finset.univ ∅ j (by simpa using hj))
    obtain ⟨α, hα⟩ := hc T
    exact ⟨⟨α, Finset.mem_univ _, hα⟩, fun β hβ => by simp at hβ⟩
  refine ⟨fun h j hj => key (fun _ j => j < s) (fun j => j < s) ?_ (fun S hS j hE => h S hS j hE) j hj,
    fun h j => key (fun _ _ => True) (fun _ => True) ?_ (fun S hS j _ => h S hS j) j trivial,
    fun h j hj => key (fun n j => s + n ≤ j) (fun j => j > s) ?_ (fun S hS j hE => h S hS j hE) j hj⟩
  · intro n j hj
    exact ⟨hj, hj, fun i hi => by omega⟩
  · intro n j _
    exact ⟨trivial, trivial, fun _ _ => trivial⟩
  · intro n j hj
    exact ⟨by omega, by omega, fun i hi => by omega⟩
end GlobalTheory.CompanionTheory.CosieveMV
