-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_bound_liftEquiv_toReal_mul_borelGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:46:12.731358+00:00
-- url     : https://prove2.me/submissions/5339a07b-2b10-4921-8074-362933c315b5

import Mathlib
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_2f.hex_56.Def_GroundTheory_AutomorphicForms_GL2Classical_ModerateGrowth
import Theorems.hex_43.hex_4a.Thm_GroundTheory_Automorphic_GL2Classical_exists_bound_slash_toReal_of_le_im
import Theorems.hex_cd.hex_1c.Thm_GroundTheory_Automorphic_GL2Classical_archLift_mul_left
import Theorems.hex_4b.hex_ac.Thm_GroundTheory_Automorphic_GL2Classical_det_borelGL_pos
import Theorems.hex_d8.hex_12.Thm_GroundTheory_Automorphic_GL2Classical_det_toReal
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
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
theorem _root_.solution
    (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (τ : GL (Fin 2) ℚ)
    (hτ : 0 < (τ.det.val : ℚ)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ B : ℝ, ∀ z : ℍ, t₀ ≤ z.im →
      ‖(liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) (realEmb (toReal τ * borelGL z))‖ ≤
        B * Real.sqrt z.im ^ k := by
  obtain ⟨B, hB⟩ := exists_bound_slash_toReal_of_le_im f τ ht₀
  have hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), (f : ℍ → ℂ) ∣[k] γ = f := fun γ hγ =>
    SlashInvariantForm.slash_action_eqn f γ hγ
  have hτR : 0 < (toReal τ).det.val := by rw [det_toReal]; exact_mod_cast hτ
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ,
      c = (((toReal τ).det.val : ℂ) ^ (k - 1))⁻¹ * (Real.sqrt (toReal τ).det.val : ℂ) ^ k := ⟨_, rfl⟩
  refine ⟨‖c‖ * B, fun z hz => ?_⟩
  have hdet : 0 < (toReal τ * borelGL z).det.val := by
    rw [map_mul, Units.val_mul]
    exact mul_pos hτR (det_borelGL_pos z)
  have h1 := archLift_mul_left (k := k) (f : ℍ → ℂ) hτR (det_borelGL_pos z)
  rw [archLift_borelGL] at h1
  have hne : ((toReal τ).det.val : ℂ) ^ (k - 1) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hτR.ne')
  have e : archLift k f (toReal τ * borelGL z) =
      c * ((Real.sqrt z.im : ℂ) ^ k * ((f : ℍ → ℂ) ∣[k] toReal τ) z) := by
    rw [eq_inv_mul_iff_mul_eq₀ hne |>.2 h1]
    rw [hcdef]
    ring
  rw [liftEquiv_apply]
  change ‖adelicLift N k f (realEmb (toReal τ * borelGL z))‖ ≤ _
  rw [adelicLift_realEmb hf hdet, e, norm_mul, norm_mul, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hB' := hB z hz
  have hc0 := norm_nonneg c
  have hs : 0 ≤ Real.sqrt z.im ^ k := zpow_nonneg (Real.sqrt_nonneg _) _
  calc ‖c‖ * (Real.sqrt z.im ^ k * ‖((f : ℍ → ℂ) ∣[k] toReal τ) z‖)
      ≤ ‖c‖ * (Real.sqrt z.im ^ k * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB' hs) hc0
    _ = ‖c‖ * B * Real.sqrt z.im ^ k := by ring
end GroundTheory.Automorphic.GL2Classical
