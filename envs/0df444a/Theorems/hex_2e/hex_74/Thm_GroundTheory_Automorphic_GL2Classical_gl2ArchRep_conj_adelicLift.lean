-- Prove2me | Theorems.hex_2e.hex_74.Thm_GroundTheory_Automorphic_GL2Classical_gl2ArchRep_conj_adelicLift
-- name    : GroundTheory.Automorphic.GL2Classical.gl2ArchRep_conj_adelicLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:46.062557+00:00
-- url     : https://prove2.me/theorems/2e74daa8-9423-5cf6-836f-88a4386828cd
-- title:
--   GL2 Classical: gl2 Arch Rep conj adelic Lift
-- statement:
--   The GL2 Classical construction uses the gl2 Arch Rep conj adelic Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L279-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L279-L296

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Theorems.hex_8d.hex_b7.Thm_GroundTheory_Automorphic_GL2Classical_isArchSmooth_adelicLift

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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.gl2ArchRep_conj_adelicLift {f : ℍ → ℂ}
    (hf : ∀ γ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f) (hhol : MDiff f) :
    (∀ a, HarishChandra.IsUpper a → gl2ArchRep (HarishChandra.conjU cayleyGL2 (HarishChandra.e a))
        ⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ = 0) ∧
      ∀ i, gl2ArchRep (HarishChandra.conjU cayleyGL2 (HarishChandra.e (i, i)))
        ⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ =
          ![-(k : ℂ) / 2, (k : ℂ) / 2] i • ⟨adelicLift N k f, isArchSmooth_adelicLift hf hhol⟩ := by sorry
