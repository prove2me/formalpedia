-- Prove2me | Theorems.hex_00.hex_66.Thm_P2M_GlobalTheory_Cut_Cob_inR__comp_fd741ec6ddfb
-- name    : P2M_GlobalTheory_Cut_Cob_inR__comp_fd741ec6ddfb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:27.291378+00:00
-- url     : https://prove2.me/theorems/00667a4a-09e2-5f3d-952d-4f7a2d55ab3e
-- title:
--   P2 M Global Theory Cut Cob in R  comp fd741ec6ddfb: P2 M Global Theory Cut Cob in R  comp fd741ec6ddfb
-- statement:
--   The P2 M Global Theory Cut Cob in R  comp fd741ec6ddfb construction uses the P2 M Global Theory Cut Cob in R  comp fd741ec6ddfb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCoboundariesAmongBlockCocyclesLe.lean#L135-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCoboundariesAmongBlockCocyclesLe.lean#L135-L139

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
import Definitions.hex_76.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Cob
variable {D : D7} {i : D.nd.Loc} {r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))}
  {ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))} {π : D.nd.X i} {S : IdempotentChoiceData D.nd i}

theorem P2M_GlobalTheory_Cut_Cob_inR__comp_fd741ec6ddfb (hS : GoodCongruenceObjects D.nd r ρ π S) {a : D.nd.X i → MatN D.nd i} (ha : InR D.nd i r a) :
    InR' D.nd r S fun x' => a (S.p x') := by sorry

alias «GlobalTheory».«Cut».«Cob».«inR'_comp» := P2M_GlobalTheory_Cut_Cob_inR__comp_fd741ec6ddfb
