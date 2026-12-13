-- Prove2me | solution 1 for Erdos910.Rudin.Plane.leaf_order
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:31:44.276136+00:00
-- url     : https://prove2.me/submissions/064c8308-742c-4923-8370-2706ac8878e7

import Mathlib
import Definitions.hex_01.hex_71.Def_Rudin_Continuum_Lemma3

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section steps

variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)

variable {A B U r Ω}

/-- The leaf over a height is unique. -/
theorem Inv.leaf_eq {st : St} (hI : Inv A B U r Ω st) {β β' : Box} (hβ : β ∈ st.L)
    (hβ' : β' ∈ st.L) {y : ℝ} (hy : y ∈ β.C) (hy' : y ∈ β'.C) : β = β' := by
  by_contra h
  exact Set.disjoint_left.1 (hI.disj β hβ β' hβ' h) hy hy'

end steps

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

set_option linter.unusedSectionVars false

section final

variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}

variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR

theorem anc {n m : ℕ} (hnm : n ≤ m) {Z : Box} (hZ : Z ∈ (f m).L) :
    ∃ β ∈ (f n).L, β.a ≤ Z.a ∧ Z.b ≤ β.b ∧ Z.C ⊆ β.C := by
  induction m, hnm using Nat.le_induction generalizing Z with
  | base => exact ⟨Z, hZ, le_rfl, le_rfl, subset_rfl⟩
  | succ m hnm ih =>
    obtain ⟨β', hβ', h1, h2, h3⟩ := (hR m).1 Z hZ
    obtain ⟨β, hβ, h1', h2', h3'⟩ := ih hβ'
    exact ⟨β, hβ, h1'.trans h1, h2.trans h2', h3.trans h3'⟩

end final

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
set_option linter.unusedSectionVars false
variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}
variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR
theorem solution {n m : ℕ} {β Z : Box} (hβ : β ∈ (f n).L) (hZ : Z ∈ (f m).L) {y : ℝ}
    (hyβ : y ∈ β.C) (hyZ : y ∈ Z.C) : β.a ≤ Z.b := by
  rcases le_total n m with hnm | hmn
  · obtain ⟨γ, hγ, h1, -, h3⟩ := anc hr hI hR hnm hZ
    rw [(hI n).leaf_eq hβ hγ hyβ (h3 hyZ)]
    exact h1.trans ((hI m).ok Z hZ).2.1.le
  · obtain ⟨γ, hγ, -, h2, h3⟩ := anc hr hI hR hmn hβ
    have := (hI m).leaf_eq hZ hγ hyZ (h3 hyβ)
    subst this
    exact ((hI n).ok β hβ).2.1.le.trans h2
