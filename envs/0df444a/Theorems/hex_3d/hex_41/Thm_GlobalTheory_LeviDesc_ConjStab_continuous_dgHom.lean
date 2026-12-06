-- Prove2me | Theorems.hex_3d.hex_41.Thm_GlobalTheory_LeviDesc_ConjStab_continuous_dgHom
-- name    : GlobalTheory.LeviDesc.ConjStab.continuous_dgHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:00:56.738267+00:00
-- url     : https://prove2.me/theorems/3d410dba-3b19-5ebc-b4ff-036acf677f40
-- title:
--   Conj Stab: continuous dg Hom
-- statement:
--   The Conj Stab construction uses the continuous dg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteIndexLeviSubgroupUnipotentConjIntegr.lean#L30-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteIndexLeviSubgroupUnipotentConjIntegr.lean#L30-L50

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_00.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentConjLeviEqBlockUpperTwistedSylvester
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteIndexLeviSubgroupUnipotentConjIntegr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LeviDesc GlobalTheory.LeviDesc.ConjStab
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LeviDesc.ConjStab.continuous_dgHom {n a b : ℕ} (h : a + b = n) (w : Pl E) : Continuous (dgHom (E := E) h w) := by sorry
