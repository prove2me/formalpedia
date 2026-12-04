-- Prove2me | Theorems.hex_33.hex_0f.Thm_IxMeans_MeansTie2_pgOf_ranks
-- name    : IxMeans.MeansTie2.pgOf_ranks
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:19:56.19594+00:00
-- url     : https://prove2.me/theorems/330f9eb5-7f5a-5e46-9768-36431ac177d1
-- title:
--   Means Tie2: pg Of ranks
-- statement:
--   The Means Tie2 construction uses the pg Of ranks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/LeastMultipleEightGeBound.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/LeastMultipleEightGeBound.lean#L75-L80

import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
import Definitions.hex_fb.hex_9a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansBridge
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR.Links Formalism.IndefR.Obj
open IxMeans IxMeans.MeansTie2
open IxMeans IxMeans.MeansTie
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem IxMeans.MeansTie2.pgOf_ranks (R : RealDat3 D A3 Ks) (F : Face3 D A3) (I : OnIn R.toRealDat) (J : SlopeArithmeticParameters R.toRealDat)
    (hd : NeZero D.host.d) (j : Fin D.R.m) :
    (pgOf R F I J hd j).Nr = (D.R.r : ℝ) ∧ (pgOf R F I J hd j).f = (D.R.f : ℝ) ∧
      (pgOf R F I J hd j).m = (D.R.m : ℝ) ∧ (pgOf R F I J hd j).k = (D.R.k : ℝ) ∧
      (pgOf R F I J hd j).jp = D.R.m - ((j : ℕ) + 1) := by sorry
