-- Prove2me | solution 1 for Nikodym.Scaffold.emb_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:05.189654+00:00
-- url     : https://prove2.me/submissions/610e1b6a-59a3-4019-ae77-0b87ef46ab15

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
namespace Nikodym.Scaffold
theorem _root_.solution (n : ℕ) (x : R) : emb σ (n • x) = n • emb σ x := map_nsmul _ n x
end Nikodym.Scaffold
