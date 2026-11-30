-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_eq_finiteDiagonal_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:24.907432+00:00
-- url     : https://prove2.me/submissions/b4f28e05-774f-4a77-b8ac-b048b23ed046

import Mathlib
import Definitions.hex_10.hex_2f.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDoubleCoset
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Theorems.hex_1c.hex_b6.Thm_GroundTheory_Automorphic_GL2Classical_isOpen_Gamma0Level
import Theorems.hex_0a.hex_e1.Thm_GroundTheory_Automorphic_GL2Classical_detClassSubgroup_Gamma0Level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (g : FiniteAdelicGL ℚ 2) :
    ∃ γ : GL (Fin 2) ℚ, ∃ u ∈ Gamma0Level N, g = finiteDiagonal ℚ 2 γ * u := by
  obtain ⟨γ, u, hu, h⟩ := exists_eq_finiteDiagonal_mul_mul (K := ℚ) (n := 2) two_pos
    (isOpen_Gamma0Level N) (g := 1) (g' := g)
    (by rw [detClassSubgroup_Gamma0Level]; exact Subgroup.mem_top _)
  exact ⟨γ, u, hu, by rw [h, mul_one]⟩
end GroundTheory.Automorphic.GL2Classical
