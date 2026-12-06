-- Prove2me | Theorems.hex_2f.hex_fb.Thm_P2M_GlobalTheory_CptCent_entry_mem_of_mem_GLint__9e58566e9f57
-- name    : P2M_GlobalTheory_CptCent_entry_mem_of_mem_GLint__9e58566e9f57
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:15:18.43207+00:00
-- url     : https://prove2.me/theorems/2ffbb6c1-a94c-5770-9947-f61a629eb7d5
-- title:
--   P2 M Global Theory Cpt Cent entry mem of mem GLint  9e58566e9f57: P2 M Global Theory Cpt Cent entry mem of mem GLint  9e58566e9f57
-- statement:
--   The P2 M Global Theory Cpt Cent entry mem of mem GLint  9e58566e9f57 construction uses the P2 M Global Theory Cpt Cent entry mem of mem GLint  9e58566e9f57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactPartCentralizerLeConjIntegralUnitary.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactPartCentralizerLeConjIntegralUnitary.lean#L25-L28

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_bc.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjZpowersEntriesValuedBoundedOfCompactClosureStatement
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegralOfCommuteSeparableReductionStatement
import Definitions.hex_9d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactPartCentralizerLeConjIntegralUnitary
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CptCent

theorem P2M_GlobalTheory_CptCent_entry_mem_of_mem_GLint__9e58566e9f57 {K : Type} [Field K] {n : ℕ} (O : Subring K) {g : GL (Fin n) K}
    (hg : g ∈ Formalism.UG.GLint (Fin n) O) (a b : Fin n) : g.val a b ∈ O := by sorry

alias «GlobalTheory».«CptCent».«entry_mem_of_mem_GLint'» := P2M_GlobalTheory_CptCent_entry_mem_of_mem_GLint__9e58566e9f57
