-- Prove2me | Theorems.hex_47.hex_b6.Thm_GroundTheory_Automorphic_GL2Classical_exists_eq_diagonal_mul_borelGL_mul
-- name    : GroundTheory.Automorphic.GL2Classical.exists_eq_diagonal_mul_borelGL_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:49:31.919893+00:00
-- url     : https://prove2.me/theorems/47b6c2ba-a1ed-59eb-b1ad-47340f39cbc0
-- title:
--   GL2 Classical: exists eq diagonal mul borel GL mul
-- statement:
--   The GL2 Classical construction uses the exists eq diagonal mul borel GL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L157-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L157-L280

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
open RationalIdeles

theorem GroundTheory.Automorphic.GL2Classical.exists_eq_diagonal_mul_borelGL_mul {b : AdelicGL ℚ 2} (hb : b ∈ adelicBorel) :
    ∃ (δ : GL (Fin 2) ℚ) (z : ℍ) (r : ℝ) (hr : (r : ℂ) ≠ 0),
      z.im = adeleAbs ((b : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 0 0) /
        adeleAbs ((b : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 1 1) ∧
      ∃ w ∈ integralFiniteGL ℚ 2,
        b = diagonal ℚ 2 δ * realEmb (borelGL z * kGL (r : ℂ) hr) * finEmb ℚ 2 w := by sorry
