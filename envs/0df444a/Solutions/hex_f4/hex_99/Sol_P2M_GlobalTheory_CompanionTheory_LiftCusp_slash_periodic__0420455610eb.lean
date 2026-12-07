-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_LiftCusp_slash_periodic__0420455610eb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:19.971648+00:00
-- url     : https://prove2.me/submissions/4352a3a0-77ee-4983-97d9-e2c1f94d3189

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_51.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspForm
import Theorems.hex_bf.hex_c2.Thm_GroundTheory_Automorphic_GL2Classical_denom_unipReal
import Theorems.hex_ba.hex_d4.Thm_GroundTheory_Automorphic_GL2Classical_det_unipReal
import Theorems.hex_bb.hex_f0.Thm_GroundTheory_Automorphic_GL2Classical_unipReal_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftCusp
open GroundTheory.Automorphic GroundTheory.Automorphic.GL2Classical GroundTheory.Automorphic.AutomorphicForm
open AdelicGLn GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GlobalTheory.CompanionTheory.LiftCusp
theorem _root_.solution {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) {δ : GL (Fin 2) ℝ} (T : ℝ)
    {s : SL(2, ℤ)} (hs : s ∈ Gamma1 N)
    (hreal : Matrix.SpecialLinearGroup.mapGL ℝ s * δ = δ * unipReal T) (z : ℍ) :
    (f ∣[k] δ) (T +ᵥ z) = (f ∣[k] δ) z := by
  have hper : (f ∣[k] δ) ∣[k] unipReal T = f ∣[k] δ := by
    rw [← SlashAction.slash_mul, ← hreal, SlashAction.slash_mul,
      hf _ (Subgroup.mem_map_of_mem _ hs)]
  have hpos : 0 < (unipReal T).det.val := by rw [det_unipReal]; exact one_pos
  have := congrFun hper z
  rw [slash_apply, σ_of_det_pos hpos, det_unipReal, abs_one, Complex.ofReal_one, _root_.one_zpow,
    mul_one, denom_unipReal, _root_.one_zpow, mul_one, unipReal_smul] at this
  exact this
end GlobalTheory.CompanionTheory.LiftCusp
