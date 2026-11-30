-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.mem_integralFiniteAdeles_of_mem_levelIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:49:49.916614+00:00
-- url     : https://prove2.me/submissions/cc9a19b7-ac76-4ede-8b1e-beca72114e30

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
theorem _root_.solution {N : ℕ} {x : 𝔸f} (hx : x ∈ levelIdeal N) :
    x ∈ integralFiniteAdeles (𝓞 ℚ) ℚ := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact mul_mem (natCast_mem _ N) ht
end GroundTheory.Automorphic.GL2Classical
