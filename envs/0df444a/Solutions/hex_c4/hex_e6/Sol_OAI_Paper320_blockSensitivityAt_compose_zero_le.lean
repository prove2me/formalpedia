-- Prove2me | solution 1 for OAI.Paper320.blockSensitivityAt_compose_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T02:52:56.763883+00:00
-- url     : https://prove2.me/submissions/197364c9-fcce-4178-b4a3-20cb45c4c996

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/Sensitivity/Composition.lean:L106-L137
-- (upload_full_project.md Phase 4): solution for node OAI.Paper320.blockSensitivityAt_compose_zero_le. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` restates it and is proved by it.
import Mathlib
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Definitions.hex_a3.hex_09.Def_OAI_Combinatorics_Sensitivity_HammingBase
import Definitions.hex_6e.hex_9c.Def_OAI_Combinatorics_Sensitivity_RecursiveProfiles
import Definitions.hex_ff.hex_a6.Def_OAI_Combinatorics_Sensitivity_Basic
import Definitions.hex_d1.hex_db.Def_OAI_Combinatorics_Sensitivity_InitialPredicates
import Definitions.hex_c0.hex_16.Def_OAI_Combinatorics_Sensitivity_Tournament
import Definitions.hex_ce.hex_e4.Def_OAI_Combinatorics_Sensitivity_RecursiveDefinitions
import Definitions.hex_e2.hex_89.Def_OAI_Combinatorics_Sensitivity_RecursiveBlocks
import Definitions.hex_15.hex_88.Def_OAI_Combinatorics_Sensitivity_RecursiveSets
import Definitions.hex_13.hex_7e.Def_OAI_Combinatorics_Sensitivity_TournamentCounts
import Definitions.hex_42.hex_12.Def_OAI_Combinatorics_Sensitivity_RecursiveFailures
import Definitions.hex_0e.hex_c9.Def_OAI_Combinatorics_Sensitivity_RecursiveCandidates
import Definitions.hex_58.hex_9f.Def_OAI_Combinatorics_Sensitivity_Tower
import Definitions.hex_e4.hex_8d.Def_OAI_Combinatorics_Sensitivity_TowerProfiles
import Definitions.hex_c7.hex_b8.Def_OAI_Combinatorics_Sensitivity_ProfileArithmetic
import Definitions.hex_3b.hex_85.Def_OAI_Combinatorics_Sensitivity_Composition
import Theorems.hex_2f.hex_cf.Thm_OAI_Paper320_exists_blockSensitivityAt_family
import Theorems.hex_1f.hex_bb.Thm_OAI_Paper320_le_blockSensitivityAt_of_family

-- ---- from OAI.Combinatorics.Sensitivity.Composition ----
namespace OAI

/-! Disjoint Boolean composition, with each child retaining its own raw coordinates. -/

noncomputable section
open scoped Classical BigOperators

namespace Paper320

variable {I J : Type}

theorem compose_zero (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (hg : g (fun _ => false) = false) :
    compose f g (fun _ => false) = f (fun _ => false) := by
  simp [compose, hg]

theorem compose_flip_product_zero (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (C : Finset I) (D : Finset J) (hg : g (fun _ => false) = false)
    (hD : g (flip (fun _ => false) D) ≠ g (fun _ => false)) :
    compose f g (flip (fun _ => false) (C ×ˢ D)) = f (flip (fun _ => false) C) := by
  have hD' : g (flip (fun _ => false) D) = true := by
    cases he : g (flip (fun _ => false) D) <;> simp_all
  apply congrArg f
  funext i
  by_cases hi : i ∈ C
  · have he : (fun j => flip (fun _ => false) (C ×ˢ D) (i, j)) =
        flip (fun _ => false) D := by
      funext j
      simp [flip, hi]
    rw [he, hD']
    simp [flip, hi]
  · have he : (fun j => flip (fun _ => false) (C ×ˢ D) (i, j)) =
        fun _ => false := by
      funext j
      simp [flip, hi]
    rw [he, hg]
    simp [flip, hi]

section Finite
variable [Fintype I] [Fintype J]

theorem blockSensitivityAt_compose_zero_le (f : (I → Bool) → Bool)
    (g : (J → Bool) → Bool) (hg : g (fun _ => false) = false) :
    blockSensitivityAt f (fun _ => false) * blockSensitivityAt g (fun _ => false) ≤
      blockSensitivityAt (compose f g) (fun _ => false) := by
  obtain ⟨S, hS, hdS, hbS⟩ := exists_blockSensitivityAt_family f (fun _ => false)
  obtain ⟨T, hT, hdT, hbT⟩ := exists_blockSensitivityAt_family g (fun _ => false)
  have h := le_blockSensitivityAt_of_family (compose f g) (fun _ => false)
    (fun p : S × T => p.1.val ×ˢ p.2.val)
    (by
      intro p
      obtain ⟨i, hi⟩ := (hbS p.1.val p.1.property).1
      obtain ⟨j, hj⟩ := (hbT p.2.val p.2.property).1
      exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩⟩)
    (by
      intro p q hpq
      apply Finset.disjoint_left.mpr
      intro a ha hq
      obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
      obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
      by_cases hs : p.1 = q.1
      · have ht : p.2.val ≠ q.2.val := by
          intro h
          exact hpq (Prod.ext hs (Subtype.ext h))
        exact Finset.disjoint_left.mp (hdT _ p.2.property _ q.2.property ht) ha₂ hq₂
      · have hs' : p.1.val ≠ q.1.val := fun h => hs (Subtype.ext h)
        exact Finset.disjoint_left.mp (hdS _ p.1.property _ q.1.property hs') ha₁ hq₁)
    (by
      intro p
      rw [compose_flip_product_zero f g _ _ hg (hbT p.2.val p.2.property).2,
        compose_zero f g hg]
      exact (hbS p.1.val p.1.property).2)
  simpa only [Fintype.card_prod, Fintype.card_coe, hS, hT] using h

end Finite
end Paper320

end

end OAI

-- ---- platform node ----
open OAI OAI.Paper320
open scoped Classical BigOperators
variable {I J : Type}
variable [Fintype I] [Fintype J]

theorem solution (f : (I → Bool) → Bool)
    (g : (J → Bool) → Bool) (hg : g (fun _ => false) = false) :
    blockSensitivityAt f (fun _ => false) * blockSensitivityAt g (fun _ => false) ≤
      blockSensitivityAt (compose f g) (fun _ => false) := by
  first
    | exact OAI.Paper320.blockSensitivityAt_compose_zero_le f g hg
    | exact OAI.Paper320.blockSensitivityAt_compose_zero_le
    | (apply OAI.Paper320.blockSensitivityAt_compose_zero_le <;> assumption)
    | (intros; apply OAI.Paper320.blockSensitivityAt_compose_zero_le <;> assumption)
