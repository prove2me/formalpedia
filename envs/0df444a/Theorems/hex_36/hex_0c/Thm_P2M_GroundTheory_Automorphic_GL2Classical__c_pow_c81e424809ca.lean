-- Prove2me | Theorems.hex_36.hex_0c.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_pow_c81e424809ca
-- name    : P2M_GroundTheory_Automorphic_GL2Classical__c_pow_c81e424809ca
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:15:55.447019+00:00
-- url     : https://prove2.me/theorems/360c1c4a-cc77-548b-b19d-21072004f611
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical  c pow c81e424809ca: P2 M Ground Theory Automorphic GL2 Classical  c pow c81e424809ca
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical  c pow c81e424809ca construction uses the P2 M Ground Theory Automorphic GL2 Classical  c pow c81e424809ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L152-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L152-L159

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Automorphic_GL2Classical__c_pow_c81e424809ca {x : archCompact ℚ 2} {B B' : Module.End ℂ (cuspForms ℚ 2)} {c : ℂ}
    (h : ∀ ψ, σc x (B ψ) = c • B' (σc x ψ)) (j : ℕ) (ψ : cuspForms ℚ 2) :
    σc x ((B ^ j) ψ) = c ^ j • (B' ^ j) (σc x ψ) := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«σc_pow» := P2M_GroundTheory_Automorphic_GL2Classical__c_pow_c81e424809ca
