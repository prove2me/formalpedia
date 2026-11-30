-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GL2Classical_natCast_mul_mem_levelIdeal__17e424f34e82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:44:51.507124+00:00
-- url     : https://prove2.me/submissions/c3806409-5591-4ca0-a4ea-25187e4d9555

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GroundTheory.Global
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {N m : ℕ} {x : 𝔸f} (hx : x ∈ levelIdeal N) :
    (m : 𝔸f) * x ∈ levelIdeal N :=
  mul_mem_levelIdeal (natCast_mem _ m) hx
end GroundTheory.Automorphic.GL2Classical
