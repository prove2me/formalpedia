-- Prove2me | solution 1 for Nikodym.Scaffold.injOn_of_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:34:51.082824+00:00
-- url     : https://prove2.me/submissions/0d620b98-a32a-4b9c-b0fd-3772e9bf0f27

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_c5.hex_5d.Thm_Nikodym_Scaffold_eq_of_map_eq_of_box
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
attribute [local simp] Nikodym.Scaffold.mem_boxFinset



set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) {T : ℝ} (hT : 2 * T < Params.M n q)
    {A : Finset R} (hA : A ⊆ S.boxFinset T) : Set.InjOn φ ↑A := fun _x hx _y hy hxy ↦
  S.eq_of_map_eq_of_box hn hn1 hqF hq1 hT (S.mem_boxFinset.mp (hA hx))
    (S.mem_boxFinset.mp (hA hy)) hxy
end Nikodym.Scaffold
