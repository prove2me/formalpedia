-- Prove2me | solution 1 for Nikodym.Scaffold.base_injOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:28:19.780347+00:00
-- url     : https://prove2.me/submissions/b20ab057-50ac-4280-a5d4-4f386367d6dc

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_3f.hex_5b.Thm_Nikodym_Scaffold_radix_pos
import Theorems.hex_ac.hex_bf.Thm_Nikodym_Scaffold_digitMap_injOn_piFinset


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
variable (n q k)
variable {n q k}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hρ' : 2 * ρ * Real.sqrt (Fintype.card ι) < 1)
    (hq : 1 ≤ q) : Set.InjOn (base n q k) (digitSpace S n q k ρ : Set (Fin k → R)) :=
  S.digitMap_injOn_piFinset hρ' (radix n q k) (radix_pos hq)
end Nikodym.Scaffold
