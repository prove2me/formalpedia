-- Prove2me | Theorems.hex_20.hex_b0.Thm_GlobalTheory_LeviDesc_mem_integer_iff_mem_Ov
-- name    : GlobalTheory.LeviDesc.mem_integer_iff_mem_Ov
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:02:45.875505+00:00
-- url     : https://prove2.me/theorems/20b0b3d5-de93-5d6a-a028-6c260c9935d7
-- title:
--   Levi Desc: mem integer iff mem Ov
-- statement:
--   The Levi Desc construction uses the mem integer iff mem Ov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockUpperParabolicMulIntegralGL.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockUpperParabolicMulIntegralGL.lean#L12-L17

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_75.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUpperParabolicMulIntegralGL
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
open GlobalTheory GlobalTheory.LeviDesc
open ValuativeRel

theorem GlobalTheory.LeviDesc.mem_integer_iff_mem_Ov {E : Type} [Field E] [NumberField E] (w : Pl E) (x : w.adicCompletion E) :
    x ∈ 𝒪[w.adicCompletion E] ↔ x ∈ Ov E w := by sorry
