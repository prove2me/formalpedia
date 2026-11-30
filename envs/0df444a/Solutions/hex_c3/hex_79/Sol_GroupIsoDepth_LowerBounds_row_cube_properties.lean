-- Prove2me | solution 1 for GroupIsoDepth.LowerBounds.row_cube_properties
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T20:27:22.098464+00:00
-- url     : https://prove2.me/submissions/98290a59-0493-4487-a1b4-625af8413b45

import Mathlib
import Definitions.hex_d4.hex_60.Def_GroupIsoDepth_LowerBounds_RowCubes

open GroupIsoDepth.LowerBounds

theorem rowCube_affine (k : ℕ) (A : Fin k → AffineSubspace (ZMod 2) (Fin k → ZMod 2))
    (hA : ∀ j, (A j : Set (Fin k → ZMod 2)).Nonempty) :
    ∃ P : AffineSubspace (ZMod 2) (Matrix (Fin k) (Fin k) (ZMod 2)),
      (P : Set (Matrix (Fin k) (Fin k) (ZMod 2))) = rowCube A ∧
      (P.direction : Set (Matrix (Fin k) (Fin k) (ZMod 2))) = {U | ∀ j, U j ∈ (A j).direction} ∧
      Module.finrank (ZMod 2) P.direction = ∑ j, Module.finrank (ZMod 2) (A j).direction ∧
      Nat.card P = 2 ^ Module.finrank (ZMod 2) P.direction := by
  choose a ha using hA
  let D : Submodule (ZMod 2) (Matrix (Fin k) (Fin k) (ZMod 2)) :=
    { carrier := {U | ∀ j, U j ∈ (A j).direction}
      add_mem' := fun hx hy j => (A j).direction.add_mem (hx j) (hy j)
      zero_mem' := fun j => (A j).direction.zero_mem
      smul_mem' := fun c x hx j => (A j).direction.smul_mem c (hx j) }
  let a' : Matrix (Fin k) (Fin k) (ZMod 2) := fun j => a j
  let P := AffineSubspace.mk' a' D
  have hPset : (P : Set (Matrix (Fin k) (Fin k) (ZMod 2))) = rowCube A := by
    ext M
    simp only [SetLike.mem_coe, P, AffineSubspace.mem_mk', rowCube, Set.mem_ofPred_eq]
    refine forall_congr' fun j => ?_
    show M j - a j ∈ (A j).direction ↔ _
    exact AffineSubspace.vsub_right_mem_direction_iff_mem (ha j) (M j)
  have hdir : P.direction = D := AffineSubspace.direction_mk' a' D
  have haP : a' ∈ P := AffineSubspace.self_mem_mk' a' D
  refine ⟨P, hPset, by rw [hdir]; rfl, ?_, ?_⟩
  · rw [hdir]
    let e : D ≃ₗ[ZMod 2] (∀ j, (A j).direction) :=
      { toFun := fun x j => ⟨x.1 j, x.2 j⟩
        invFun := fun y => ⟨fun j => (y j).1, fun j => (y j).2⟩
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype]
  · have e : P ≃ P.direction :=
      { toFun := fun x => ⟨x.1 -ᵥ a', AffineSubspace.vsub_mem_direction x.2 haP⟩
        invFun := fun d => ⟨d.1 +ᵥ a', AffineSubspace.vadd_mem_of_mem_direction d.2 haP⟩
        left_inv := fun x => by ext1; simp
        right_inv := fun d => by ext1; simp }
    rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

theorem solution (k : ℕ) (A : Fin k → AffineSubspace (ZMod 2) (Fin k → ZMod 2)) :
    ((∀ j, (A j : Set (Fin k → ZMod 2)).Nonempty) →
      ∃ P : AffineSubspace (ZMod 2) (Matrix (Fin k) (Fin k) (ZMod 2)),
        (P : Set (Matrix (Fin k) (Fin k) (ZMod 2))) = rowCube A ∧
        (P.direction : Set (Matrix (Fin k) (Fin k) (ZMod 2))) = {U | ∀ j, U j ∈ (A j).direction} ∧
        Module.finrank (ZMod 2) P.direction = ∑ j, Module.finrank (ZMod 2) (A j).direction ∧
        Nat.card P = 2 ^ Module.finrank (ZMod 2) P.direction) ∧
    (∀ X ∈ rowCube A, ∀ Y ∈ rowCube A,
      let path : ℕ → Matrix (Fin k) (Fin k) (ZMod 2) := fun t j => if (j : ℕ) < t then Y j else X j
      (∀ t ≤ k, path t ∈ rowCube A) ∧ path 0 = X ∧ path k = Y ∧
        ∀ t < k, ∀ j : Fin k, (j : ℕ) ≠ t → path t j = path (t + 1) j) := by
  refine ⟨rowCube_affine k A, ?_⟩
  intro X hX Y hY path
  refine ⟨fun t _ j => ?_, ?_, ?_, fun t _ j hj => ?_⟩
  · simp only [path]
    split_ifs
    · exact hY j
    · exact hX j
  · funext j; simp [path]
  · funext j; simp [path, j.isLt]
  · simp only [path]
    have : (j : ℕ) < t ↔ (j : ℕ) < t + 1 := by omega
    simp only [this]
