-- Prove2me | Theorems.hex_24.hex_a0.Thm_P2M_GlobalTheory_LeviDesc_CptLevi_isClosed_parP__97d80abcbf92
-- name    : P2M_GlobalTheory_LeviDesc_CptLevi_isClosed_parP__97d80abcbf92
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:12:27.861555+00:00
-- url     : https://prove2.me/theorems/24a07667-0ac9-5d94-a875-07da63787bf8
-- title:
--   P2 M Global Theory Levi Desc Cpt Levi is Closed par P  97d80abcbf92: P2 M Global Theory Levi Desc Cpt Levi is Closed par P  97d80abcbf92
-- statement:
--   The P2 M Global Theory Levi Desc Cpt Levi is Closed par P  97d80abcbf92 construction uses the P2 M Global Theory Levi Desc Cpt Levi is Closed par P  97d80abcbf92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompactPartParabolicCentralizerIffBlockDiagon.lean#L151-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompactPartParabolicCentralizerIffBlockDiagon.lean#L151-L163

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_6f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralEqClosedSubgroupConjAverage
import Definitions.hex_0e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerBlockLeParabolic
import Definitions.hex_97.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartParabolicCentralizerIffBlockDiagon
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
open GlobalTheory GlobalTheory.LeviDesc GlobalTheory.LeviDesc.CptLevi
open Topology
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_LeviDesc_CptLevi_isClosed_parP__97d80abcbf92 (a n : ℕ) (w : Pl E) : IsClosed (GlobalTheory.LeviDesc.parP a n w : Set (GLw n w)) := by sorry

alias «GlobalTheory».«LeviDesc».«CptLevi».«isClosed_parP'» := P2M_GlobalTheory_LeviDesc_CptLevi_isClosed_parP__97d80abcbf92
