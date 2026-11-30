-- Prove2me | Theorems.hex_03.hex_f3.Thm_GroundTheory_Automorphic_GL2Classical_mem_cuspForms_of_isZFinite
-- name    : GroundTheory.Automorphic.GL2Classical.mem_cuspForms_of_isZFinite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:17:19.918126+00:00
-- url     : https://prove2.me/theorems/03f36a21-b1a6-59b6-b5d3-7b44f6e73cf6
-- title:
--   GL2 Classical: mem cusp Forms of is ZFinite
-- statement:
--   The GL2 Classical construction uses the mem cusp Forms of is ZFinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical.lean#L35-L40

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.mem_cuspForms_of_isZFinite (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hZ : IsZFinite (⟨(liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ),
      (liftEquiv_cuspForm_spec f).2.1.1⟩ : archSmooth ℚ 2)) :
    (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) ∈ cuspForms ℚ 2 := by sorry
