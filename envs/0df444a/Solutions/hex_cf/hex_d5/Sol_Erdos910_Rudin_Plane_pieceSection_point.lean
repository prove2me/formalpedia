-- Prove2me | solution 1 for Erdos910.Rudin.Plane.pieceSection_point
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:36:08.969108+00:00
-- url     : https://prove2.me/submissions/c31544e8-bbdc-4869-9103-8297796b4d89

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_4f.hex_fc.Thm_Erdos910_Rudin_Chains_comp_Islice

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem approx_succ_subset_orect (s d : ℕ) (h : approx S₀ (s + 1) d ⊆ rect (stages S₀ (s + 1)).L) :
    approx S₀ s (d + 1) ⊆ orect (stages S₀ s).L := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
  exact (image_mono h).trans hs.mapsTo.image_subset

theorem approx_subset_rect (s d : ℕ) : approx S₀ s d ⊆ rect (stages S₀ s).L := by
  induction d generalizing s with
  | zero => exact subset_rfl
  | succ d ih => exact (approx_succ_subset_orect S₀ s d (ih _)).trans (orect_subset_rect _)

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem Islice_indep {s : ℕ} {x x' y : ℝ} (hxx : InRun (stages S₀ s).L (stages S₀ s).m x x')
    (h : (x, y) ∈ Islice S₀ s) : (x', y) ∈ Islice S₀ s :=
  mem_iInter.2 fun d => approx_indep S₀ d s x x' y hxx (mem_iInter.1 h d)

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

theorem Section.bounds : (1 : ℝ) ≤ U.i ∧ (U.i : ℝ) ≤ U.j ∧ (U.j : ℝ) + 2 ≤ (stage U.k).L :=
  ⟨by exact_mod_cast U.one_le_i, by exact_mod_cast U.i_le_j,
    by exact_mod_cast (U.j_lt : U.j + 1 < (stage U.k).L)⟩

theorem mem_Islice_iff {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) :
    (x, y) ∈ Islice (base planeHomeomorph) (U.k + 1) ↔ y ∈ heights U := by
  obtain ⟨-, hij, -⟩ := Section.bounds U
  have hiX : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  exact ⟨fun h => Islice_indep _ (Section.inRun U hx hiX) h,
    fun h => Islice_indep _ (Section.inRun U hiX hx) h⟩

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Nat

variable {N u k L m L' m' : ℕ}

end Nat

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

namespace Piece

end Piece

open Piece

variable {S₀}

namespace Piece

end Piece

/-- Points of `I` in a piece go to points of `I`. -/
theorem IsPiece.mem_Islice {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {x y : ℝ}
    (hx : x ∈ Icc (pc.c : ℝ) pc.e) (hy : y ∈ Icc (0 : ℝ) 1) (hI : (x, y) ∈ Islice S₀ (s + d)) :
    (pc.hor x, pc.hgt y) ∈ Islice S₀ s := by
  rw [← h.formula x hx y hy, ← comp_Islice S₀ s d]
  exact mem_image_of_mem _ hI

end Chains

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

section piece

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

theorem pieceSection_k : (pieceSection U h).k = U.k + d := rfl

theorem pieceSection_i : ((pieceSection U h).i : ℝ) = pc.c := rfl

theorem pieceSection_j : ((pieceSection U h).j : ℝ) + 1 = pc.e := by
  have := h.run.1
  show (((pc.e - 1 : ℕ)) : ℝ) + 1 = pc.e
  rw [Nat.cast_sub (by omega)]; simp

theorem pieceSection_phi :
    (stage (pieceSection U h).k).φ = (stage U.k).φ ∘ comp (base planeHomeomorph) (U.k + 1) d :=
  phi_add U.k d

end piece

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
variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h
theorem solution {x y : ℝ} (hx : x ∈ Icc (pc.c : ℝ) pc.e)
    (hy : y ∈ heights (pieceSection U h)) :
    (stage (pieceSection U h).k).φ (x, y) = (stage U.k).φ (pc.hor x, pc.hgt y) ∧
      pc.hgt y ∈ heights U := by
  have hy01 := heights_subset_Icc _ hy
  refine ⟨by rw [pieceSection_phi, Function.comp_apply, h.formula _ hx _ hy01], ?_⟩
  have hI : (x, y) ∈ Islice (base planeHomeomorph) (U.k + 1 + d) := by
    have hxX : x ∈ Icc ((pieceSection U h).i : ℝ) ((pieceSection U h).j + 1) := by
      rw [pieceSection_i, pieceSection_j]; exact hx
    have := (mem_Islice_iff (pieceSection U h) hxX).2 hy
    rwa [pieceSection_k, Nat.add_right_comm] at this
  exact (mem_Islice_iff U (hor_mem_Icc_prime U h hx)).1 (h.mem_Islice hx hy01 hI)
