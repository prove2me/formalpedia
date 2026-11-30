-- Prove2me | solution 1 for Hadamard.ZeroSetMultiplicity.zWithMultiplicity_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:35:24.953865+00:00
-- url     : https://prove2.me/submissions/9e0880aa-c9a0-4f0f-b9c1-e2cc85f2f223

import Definitions.hex_9f.hex_16.Def_Hadamard_ZeroSet
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity

set_option autoImplicit false
open scoped BigOperators
open Hadamard
open Hadamard.ZeroSetMultiplicity
variable {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f)
namespace Hadamard.ZeroSetMultiplicity
theorem _root_.solution (ρ : Z.Zero) (k : Fin (Z.mult ρ)) :
    Z.zWithMultiplicity ⟨ρ, k⟩ = Z.z ρ := rfl
end Hadamard.ZeroSetMultiplicity
