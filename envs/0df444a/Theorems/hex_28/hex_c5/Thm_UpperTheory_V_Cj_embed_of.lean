-- Prove2me | Theorems.hex_28.hex_c5.Thm_UpperTheory_V_Cj_embed_of
-- name    : UpperTheory.V.Cj.embed_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:43:19.386649+00:00
-- url     : https://prove2.me/theorems/28c56c83-4049-5cc7-b9dc-a9b71d111864
-- title:
--   Cj: embed of
-- statement:
--   The Cj construction uses the embed of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/CobordismLinearRelations/ClozelConjCOfSteps.lean#L162-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/CobordismLinearRelations/ClozelConjCOfSteps.lean#L162-L203

import Definitions.hex_71.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartHOfSs
import Definitions.hex_69.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HasCapOneFn
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Definitions.hex_95.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ClozelConjCOf
import Definitions.hex_e1.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_ClozelConjCOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.LFun
open UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Cj

theorem UpperTheory.V.Cj.embed_of (hH : PartH) (h1 : RelFacts) (h2 : PartA) (h3 : RelOnto) (h4 : HarmSub) (h5 : HarmNe) (h6 : HarmInj) (h7 : IrrCo)
    (h8 : Graph) (h9 : FrameEx) (h10 : OneReal) (h11 : CuspRapid) : Embed := by sorry
