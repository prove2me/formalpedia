-- Prove2me | solution 1 for P2M_Nikodym_Scaffold_abs_base_le_M__5ba8dd0c8208
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:36:46.07513+00:00
-- url     : https://prove2.me/submissions/6e5dc6fa-84d5-4df0-a4a2-736f75c26a16

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_a1.hex_54.Thm_Nikodym_Scaffold_abs_base_le_M

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : 1 ≤ n) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (ε : ι) :
    |σ ε (base n q k w)| ≤ ρ * (k + 1) * Params.M n q := by
  refine (abs_base_le_M S hn hq hρ hw ε).trans ?_
  have hM : (0 : ℝ) ≤ Params.M n q := Nat.cast_nonneg _
  nlinarith
end Nikodym.Scaffold
