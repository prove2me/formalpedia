-- Prove2me | Theorems.hex_18.hex_85.Thm_P2M_CompanionTheory_Exh_midP__9c79a1ef2124
-- name    : P2M_CompanionTheory_Exh_midP__9c79a1ef2124
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:50:43.239501+00:00
-- url     : https://prove2.me/theorems/18858727-dba4-5d47-8258-cbff204cf0ee
-- title:
--   P2 M Companion Theory Exh mid P  9c79a1ef2124: P2 M Companion Theory Exh mid P  9c79a1ef2124
-- statement:
--   The P2 M Companion Theory Exh mid P  9c79a1ef2124 construction uses the P2 M Companion Theory Exh mid P  9c79a1ef2124 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/EmbeddingMiddleFactorTriple.lean#L100-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/EmbeddingMiddleFactorTriple.lean#L100-L110

import Definitions.hex_b8.hex_62.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_CuspEmbP
import Definitions.hex_d7.hex_7b.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_MidGen
import Definitions.hex_94.hex_e4.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_MidExact
import Definitions.hex_db.hex_7d.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EquivTripleProductOfIso
import Definitions.hex_20.hex_43.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EmbeddingMiddleFactorTriple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.ProdFlatten
open GlobalTheory.LocGL.ProjLine (quot quotMk)
open CompanionTheory CompanionTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

variable (k)

theorem P2M_CompanionTheory_Exh_midP__9c79a1ef2124 (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) : MidP k := by sorry

alias «CompanionTheory».«Exh».«midP'» := P2M_CompanionTheory_Exh_midP__9c79a1ef2124
