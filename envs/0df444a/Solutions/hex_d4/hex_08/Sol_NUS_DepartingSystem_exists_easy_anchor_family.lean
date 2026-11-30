-- Prove2me | solution 1 for NUS.DepartingSystem.exists_easy_anchor_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:27:37.128408+00:00
-- url     : https://prove2.me/submissions/dbe4ac87-17e1-48b0-9c6b-8e29e58e0b66

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_31.hex_7d.Thm_NUS_exists_easy_configuration_family
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace DepartingSystem
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {V : Type*}
    [Fintype V] [DecidableEq V] {B : LiveBlocks n V}
    (D : DepartingSystem P B) (i : V) (h2 : 2 ≤ (D.easyLabels i).card) :
    ∃ F : Finset (Configuration V),
      F.card = (D.easyLabels i).card ∧
      Set.InjOn Configuration.j (F : Set (Configuration V)) ∧
      Set.InjOn Configuration.τ (F : Set (Configuration V)) ∧
      ∀ (T : Finset V) (c : Configuration V), c ∈ F → Hits T c →
        ∃ j : OtherLabel i, j ∈ D.easyLabels i ∧ j.1 ∈ T := by
  classical
  let E : Finset V := (D.easyLabels i).image Subtype.val
  have hEcard : E.card = (D.easyLabels i).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact Subtype.ext hab
  have hiE : i ∉ E := by
    intro hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
    exact j.2 hji
  obtain ⟨F, hcard, hjinj, hτinj, hhit⟩ :=
    exists_easy_configuration_family i E hiE (by simpa [hEcard] using h2)
  refine ⟨F, hcard.trans hEcard, hjinj, hτinj, ?_⟩
  intro T c hcF hcHit
  obtain ⟨v, hvT, hvE⟩ := hhit T c hcF hcHit
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hvE
  exact ⟨j, hj, hvT⟩
end DepartingSystem
end NUS
