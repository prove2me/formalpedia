-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.kappa_share_of_extension_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:28:26.722441+00:00
-- url     : https://prove2.me/submissions/cadc6f3a-7f68-4a5d-b6fc-b9facb11a44e

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_16.hex_62.Thm_Formalism_MainNotions_G_Joints_type_one_hypothesis_to_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C₀ CH CE1 CE2 Ckap Cc Cs : ℝ)
    (h : Formalism.MainNotions.ColumnSystems.ExtendedModelRank D C₀ CH CH CH CH CH CE1 CE2 Ckap Cc)
    (h2 : ∀ X : Formalism.MainNotions.ColumnSystems.Loc, Formalism.MainNotions.ColumnSystems.D1num X → Formalism.MainNotions.ColumnSystems.HIext C₀ CH CH CH CH CH X → Formalism.MainNotions.ColumnSystems.CBound Cc X →
      ∀ mm : ℝ, 0 ≤ mm → mm ≤ X.b' / (X.k * X.Q * X.Y) →
        kappaMarginBound Ckap X.N X.k X.Q mm X.N1 X.b' X.Y (X.E0 C₀ CE1 CE2) X.a (X.La C₀) ≤ Cs * X.N * X.N1 / X.Y) :
    admB3 D C₀ CH CE1 CE2 Ckap Cc Cs := by
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m hm TT G' N₁ Y Yb a b' bl bu ccl Dp cStar aT bT c hS hH hW hc mm h0 h1
  exact ⟨@h (orbitLocalData p n' m TT G' N₁ Y Yb a b' bl bu ccl Dp cStar aT bT c) hm W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w hS
      ⟨type_one_hypothesis_to_local aT bT c hH, hW⟩ hc mm h0,
    h2 (orbitLocalData p n' m TT G' N₁ Y Yb a b' bl bu ccl Dp cStar aT bT c) ⟨hS.1.prime, hS.1.five_le, hS.1.two_le, hS.1.even⟩
      ⟨type_one_hypothesis_to_local aT bT c hH, hW⟩ hc mm h0 h1⟩
end Formalism.MainNotions.G.Joints
