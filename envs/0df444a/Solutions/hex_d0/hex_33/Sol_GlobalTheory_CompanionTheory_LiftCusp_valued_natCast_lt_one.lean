-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftCusp.valued_natCast_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:07:46.607426+00:00
-- url     : https://prove2.me/submissions/599ce0cc-916d-46bf-88a8-b351c3ec21d9

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_51.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspForm
import Theorems.hex_79.hex_ba.Thm_GlobalTheory_CompanionTheory_LiftCusp_valued_natCast_lt_one_of_mem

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
theorem _root_.solution (v : Ad3.Pl) (h : Ad3.pOf v ∣ N) :
    Valued.v ((N : ℕ) : Ad3.Qv v) < 1 := by
  have hm : ((Ad3.pOf v : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
  refine valued_natCast_lt_one_of_mem v N ?_
  obtain ⟨c, hc⟩ := h
  rw [hc, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hm
end GlobalTheory.CompanionTheory.LiftCusp
