-- Prove2me | solution 1 for Nikodym.Scaffold.card_digitSpace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:17:38.54314+00:00
-- url     : https://prove2.me/submissions/a8f4118c-3bb9-4101-bcdc-11148b871aee

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) :
    (digitSpace S n q k ρ).card = ∏ i, (S.boxFinset (ρ * radix n q k i)).card :=
  Fintype.card_piFinset _
end Nikodym.Scaffold
