-- Prove2me | solution 1 for UpperTheory.V.Af.Smo.psiInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:39:17.663242+00:00
-- url     : https://prove2.me/submissions/b908accb-15df-4328-866f-7c1b6df1e444

import Mathlib
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_c8.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_PsiInf
import Theorems.hex_46.hex_10.Thm_GroundTheory_Global_addChar_map_finsetSum
import Theorems.hex_00.hex_3d.Thm_GroundTheory_Global_adelicChar_infiniteAdeleInl
import Theorems.hex_30.hex_2d.Thm_GroundTheory_Global_infiniteAdelicChar_apply_of_isReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (whittaker)
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc sFin sLoc)
open UpperTheory.V UpperTheory.V.Af.Smo
open UpperTheory.V.TR (Rinf Lie chart infGL pInf sInf toL lmul oneL invSet CuspSub)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology
namespace UpperTheory.V.Af.Smo
theorem _root_.solution :
    UpperTheory.V.Af.Smo.PsiInf := by
  intro E _ _ _ x
  have h : GroundTheory.Global.adelicChar E (sInf E x) = 𝐞 (-∑ v, x v) := by
    have e : sInf E x = GroundTheory.Global.infiniteAdeleInl (TR.infEq E x) := rfl
    rw [e, GroundTheory.Global.adelicChar_infiniteAdeleInl, ← Finset.sum_neg_distrib, GroundTheory.Global.addChar_map_finsetSum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [GroundTheory.Global.infiniteAdelicChar_apply_of_isReal (IsTotallyReal.isReal w)]
    have e2 : InfinitePlace.Completion.extensionEmbeddingOfIsReal (IsTotallyReal.isReal w) (TR.infEq E x w) = x w :=
      (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w)).apply_symm_apply (x w)
    rw [e2]
  exact congrArg (fun z : Circle => (z : ℂ)) h
end UpperTheory.V.Af.Smo
