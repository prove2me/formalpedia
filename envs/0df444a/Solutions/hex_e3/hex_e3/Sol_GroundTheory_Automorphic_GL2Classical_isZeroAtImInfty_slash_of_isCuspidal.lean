-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isZeroAtImInfty_slash_of_isCuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:03.650708+00:00
-- url     : https://prove2.me/submissions/9418b8e1-e733-45e7-857c-535b216bb538

import Mathlib
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_93.hex_58.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspConverse
import Theorems.hex_48.hex_44.Thm_GroundTheory_Automorphic_GL2Classical_isZeroAtImInfty_of_integral_vadd_eq_zero
import Theorems.hex_7f.hex_3b.Thm_GroundTheory_Automorphic_GL2Classical_constantTerm_liftEquiv_finiteDiagonal_inv
import Theorems.hex_bf.hex_15.Thm_GroundTheory_Automorphic_GL2Classical_isBoundedAtImInfty_slash_toReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hcusp : IsCuspidal (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ)) (δ : GL (Fin 2) ℚ)
    (hδ : 0 < (δ.det.val : ℚ)) : IsZeroAtImInfty ((f : ℍ → ℂ) ∣[k] toReal δ) := by
  obtain ⟨M, hM, hper, hct⟩ := constantTerm_liftEquiv_finiteDiagonal_inv f.toSlashInvariantForm δ hδ
  refine isZeroAtImInfty_of_integral_vadd_eq_zero (M := M) (by exact_mod_cast hM) hper
    (f.holo'.slash k (toReal δ)) (isBoundedAtImInfty_slash_toReal f δ) fun z => ?_
  obtain ⟨c, hc, he⟩ := hct z
  have h0 := hcusp 1 one_pos (by norm_num) (realEmb (borelGL z) * finEmb ℚ 2 (finiteDiagonal ℚ 2 δ⁻¹))
  rw [he] at h0
  exact (mul_eq_zero.1 h0).resolve_left hc
end GroundTheory.Automorphic.GL2Classical
