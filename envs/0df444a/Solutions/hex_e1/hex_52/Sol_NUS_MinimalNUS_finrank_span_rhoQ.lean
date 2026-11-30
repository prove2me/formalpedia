-- Prove2me | solution 1 for NUS.MinimalNUS.finrank_span_rhoQ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:30:29.778002+00:00
-- url     : https://prove2.me/submissions/eed02144-c472-4d76-b3ae-613622dbc4fd

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_d8.hex_59.Thm_NUS_MinimalNUS_rho_cast_dot_one
import Theorems.hex_92.hex_ae.Thm_NUS_MinimalNUS_eq_const_of_rho_dot_eq_zero

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
namespace NUS.MinimalNUS
theorem _root_.solution (P : S.Pairing) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (S.rhoQ P))) = n - 1 := by
  classical
  have hn := S.two_le
  set R : Matrix (Sym2 (Fin n)) (Fin n) ℚ := Matrix.of fun t => S.rhoQ P t with hRdef
  -- the kernel of `x ↦ (⟨ρ_t, x⟩)_t` is the line of constant vectors
  have hker : LinearMap.ker R.mulVecLin = Submodule.span ℚ {fun _ => (1 : ℚ)} := by
    apply le_antisymm
    · intro x hxk
      have hx : ∀ t, (fun k => ((S.rho P t k : ℤ) : ℚ)) ⬝ᵥ x = 0 := by
        intro t
        have := LinearMap.mem_ker.mp hxk
        exact congrFun this t
      have hconst := S.eq_const_of_rho_dot_eq_zero P x hx
      refine Submodule.mem_span_singleton.mpr ⟨x ⟨0, by omega⟩, ?_⟩
      funext k
      simp [hconst k ⟨0, by omega⟩]
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
      funext t
      simpa [hRdef, Matrix.mulVecLin_apply, Matrix.mulVec, rhoQ] using
        S.rho_cast_dot_one (R := ℚ) P t
  have hkerrank : Module.finrank ℚ (LinearMap.ker R.mulVecLin) = 1 := by
    rw [hker]
    refine finrank_span_singleton ?_
    intro hzero
    have := congrFun hzero ⟨0, by omega⟩
    norm_num at this
  have hrn := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  rw [hkerrank, Module.finrank_pi] at hrn
  have hrank : R.rank = n - 1 := by
    have : R.rank + 1 = n := by
      rw [Matrix.rank]
      simpa using hrn
    omega
  have hspan := R.rank_eq_finrank_span_row
  rw [hrank] at hspan
  have hrange : Set.range R.row = Set.range (S.rhoQ P) := rfl
  rw [hrange] at hspan
  exact hspan.symm
end NUS.MinimalNUS
