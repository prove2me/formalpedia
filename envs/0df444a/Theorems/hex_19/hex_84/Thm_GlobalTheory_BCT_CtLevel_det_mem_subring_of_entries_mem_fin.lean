-- Prove2me | Theorems.hex_19.hex_84.Thm_GlobalTheory_BCT_CtLevel_det_mem_subring_of_entries_mem_fin
-- name    : GlobalTheory.BCT.CtLevel.det_mem_subring_of_entries_mem_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:34:55.937814+00:00
-- url     : https://prove2.me/theorems/19841456-73ef-5dea-a49c-95883686ed2a
-- title:
--   Ct Level: det mem subring of entries mem fin
-- statement:
--   The Ct Level construction uses the det mem subring of entries mem fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockLevelsEqIntegralGLOfUnramified.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockLevelsEqIntegralGLOfUnramified.lean#L18-L21

import Mathlib
import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DgMatOne
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_86.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLevelsEqIntegralGLOfUnramified
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.CtLevel
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.CtLevel

theorem GlobalTheory.BCT.CtLevel.det_mem_subring_of_entries_mem_fin {R : Type} [CommRing R] (O : Subring R) {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (hA : ∀ i j, A i j ∈ O) : A.det ∈ O := by sorry
