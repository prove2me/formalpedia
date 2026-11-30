-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_mem_Gamma0_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:56:46.938975+00:00
-- url     : https://prove2.me/submissions/f8399763-74ad-4b55-a11e-1029a3e8fbf5

import Mathlib
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Theorems.hex_5e.hex_b5.Thm_GroundTheory_Automorphic_GL2Classical_exists_int_of_finiteDiagonal_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CongruenceSubgroup
open GroundTheory.Global
open scoped MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {γ : GL (Fin 2) ℚ} (hγ : finiteDiagonal ℚ 2 γ ∈ Gamma0Level N)
    (hdet : 0 < (γ.det.val : ℚ)) :
    ∃ σ ∈ Gamma0 N, Matrix.SpecialLinearGroup.mapGL ℚ σ = γ := by
  obtain ⟨A, hA, hN, hd⟩ := exists_int_of_finiteDiagonal_mem N hγ
  have hdetA : ((A.det : ℤ) : ℚ) = γ.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    have e : (Int.castRingHom ℚ).mapMatrix A = (γ : Matrix (Fin 2) (Fin 2) ℚ) := by
      ext i j
      exact hA i j
    rw [← e, ← RingHom.map_det]
    rfl
  have h1 : A.det = 1 := by
    rcases hd with h | h
    · exact h
    · rw [h] at hdetA
      rw [← hdetA] at hdet
      norm_num at hdet
  refine ⟨(⟨A, h1⟩ : SL(2, ℤ)), ?_, Units.ext (Matrix.ext fun i j => hA i j)⟩
  exact Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 hN)
end GroundTheory.Automorphic.GL2Classical
