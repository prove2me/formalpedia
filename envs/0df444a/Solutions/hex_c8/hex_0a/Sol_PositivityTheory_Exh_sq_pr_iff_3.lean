-- Prove2me | solution 3 for PositivityTheory.Exh.sq_pr_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:05:38.809028+00:00
-- url     : https://prove2.me/submissions/1471d218-5934-4bd3-8a23-23f45bf4b201

import Definitions.hex_af.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_CuspEmbP
import Definitions.hex_80.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidGen
import Definitions.hex_a2.hex_b2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidExact
import Definitions.hex_36.hex_1a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_EquivTripleProductOfIso
import Definitions.hex_ad.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_EmbeddingMiddleFactorTriple
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_61.hex_68.Thm_GroundTheory_Automorphic_Parabolic_HasCentralChar_one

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
open PositivityTheory PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
unseal GlobalTheory.ProdFlatten.one GlobalTheory.ProdFlatten.two GlobalTheory.ProdFlatten.mp GlobalTheory.ProdFlatten.pr GlobalTheory.ProdFlatten.Iso GlobalTheory.ProdFlatten.Sm
attribute [local semireducible] Emb Sq FL
theorem solution (x : IrrGL k) {a : ℕ} (z : Fin a → IrrGL k) (hd : ∑ i, (z i).1 = x.1) :
    Sq (one x) (pr z hd) ↔ IsSubquotient x.rep (prodIrr z hd) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold one; try unfold IsSubquotient; try unfold x.rep; first | tauto | simp_all | grind | aesop)
