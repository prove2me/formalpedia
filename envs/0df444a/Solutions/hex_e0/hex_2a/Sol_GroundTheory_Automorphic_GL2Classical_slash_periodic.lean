-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.slash_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:12:03.473017+00:00
-- url     : https://prove2.me/submissions/9ebea25a-3727-4f83-99ba-9ba321c8fe70

import Mathlib
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_1c.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Periodic
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Theorems.hex_16.hex_fc.Thm_GroundTheory_Automorphic_GL2Classical_toReal_unipRat
import Theorems.hex_ba.hex_d4.Thm_GroundTheory_Automorphic_GL2Classical_det_unipReal
import Theorems.hex_bf.hex_c2.Thm_GroundTheory_Automorphic_GL2Classical_denom_unipReal
import Theorems.hex_bb.hex_f0.Thm_GroundTheory_Automorphic_GL2Classical_unipReal_smul
import Theorems.hex_d8.hex_12.Thm_GroundTheory_Automorphic_GL2Classical_det_toReal
import Theorems.hex_f3.hex_91.Thm_GroundTheory_Automorphic_GL2Classical_exists_mem_Gamma0_of_mem
import Theorems.hex_16.hex_af.Thm_GroundTheory_Automorphic_GL2Classical_toReal_mapGL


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
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) {δ : GL (Fin 2) ℚ} (q : ℚ)
    (hmem : finiteDiagonal ℚ 2 (δ * unipRat q * δ⁻¹) ∈ Gamma0Level N) (z : ℍ) :
    (f ∣[k] toReal δ) ((q : ℝ) +ᵥ z) = (f ∣[k] toReal δ) z := by
  have hdet : 0 < ((δ * unipRat q * δ⁻¹).det.val : ℚ) := by
    have h1 : (unipRat q).det.val = 1 := by
      have := det_unipReal (q : ℝ)
      rw [← toReal_unipRat, det_toReal] at this
      exact_mod_cast this
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, h1, mul_one, Units.val_inv_eq_inv_val,
      mul_inv_cancel₀ (Units.ne_zero _)]
    exact one_pos
  obtain ⟨s, hs, hsδ⟩ := exists_mem_Gamma0_of_mem N hmem hdet
  have hreal : Matrix.SpecialLinearGroup.mapGL ℝ s * toReal δ = toReal δ * unipReal q := by
    rw [← toReal_mapGL, hsδ, map_mul, map_mul, map_inv, toReal_unipRat, inv_mul_cancel_right]
  have hper : (f ∣[k] toReal δ) ∣[k] unipReal q = f ∣[k] toReal δ := by
    rw [← SlashAction.slash_mul, ← hreal, SlashAction.slash_mul,
      hf _ (Subgroup.mem_map_of_mem _ hs)]
  have hpos : 0 < (unipReal q).det.val := by rw [det_unipReal]; exact one_pos
  have := congrFun hper z
  rw [slash_apply, σ_of_det_pos hpos, det_unipReal, abs_one, Complex.ofReal_one, _root_.one_zpow,
    mul_one, denom_unipReal, _root_.one_zpow, mul_one, unipReal_smul] at this
  exact this
end GroundTheory.Automorphic.GL2Classical
