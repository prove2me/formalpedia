-- Prove2me | solution 1 for CompanionTheory.Exh.iso_single
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:45:59.727172+00:00
-- url     : https://prove2.me/submissions/7ade058c-6088-437e-ac71-1a479bc1c16d

import Definitions.hex_b8.hex_62.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_CuspEmbP
import Definitions.hex_d7.hex_7b.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_MidGen
import Definitions.hex_94.hex_e4.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_MidExact
import Definitions.hex_db.hex_7d.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EquivTripleProductOfIso
import Definitions.hex_20.hex_43.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EmbeddingMiddleFactorTriple
import Theorems.hex_f9.hex_09.Thm_CompanionTheory_Exh_iso_one_pr
import Theorems.hex_77.hex_72.Thm_GlobalTheory_ProdFlatten_iso_trans
import Theorems.hex_d7.hex_48.Thm_GlobalTheory_ProdFlatten_pr_congr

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
theorem solution (σ : IrrGL k) (h : ∑ a, ([σ].get a).1 = σ.1) : Iso (one σ) (pr [σ].get h) := by
  exact iso_trans (iso_one_pr σ (by simp)) (pr_congr (by simp) _ h)
