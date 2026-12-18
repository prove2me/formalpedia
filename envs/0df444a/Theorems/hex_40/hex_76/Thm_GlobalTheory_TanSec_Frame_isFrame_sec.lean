-- Prove2me | Theorems.hex_40.hex_76.Thm_GlobalTheory_TanSec_Frame_isFrame_sec
-- name    : GlobalTheory.TanSec.Frame.isFrame_sec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:23:46.862668+00:00
-- url     : https://prove2.me/theorems/4076ca54-050d-53fb-8aa6-55ac506e2649
-- title:
--   Frame: is Frame sec
-- statement:
--   The Frame construction uses the is Frame sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentSectionsFormFrame.lean#L195-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentSectionsFormFrame.lean#L195-L200

import Mathlib
import Definitions.hex_a4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionChart
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField TopologicalSpace MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.LieMet GlobalTheory.LocM GlobalTheory.LocM.TanPair GlobalTheory.DualPull
open GlobalTheory.Twist (resM resM_self)
open ReciprocityTheory.ChartRestriction.G.Pdiv (specO ptMap LieG dualScale)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TanSec GlobalTheory.TanSec.Frame
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Geo GlobalTheory.ShFam GlobalTheory.ShFam.Pad

theorem GlobalTheory.TanSec.Frame.isFrame_sec : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W)
    (i₀ : Idx H p) (Z : GlobalTheory.LocM.Mdl Y i₀) (r : ℕ) (x : Fin r → GlobalTheory.ShFam.Pad.Letter Dw), Function.Bijective x →
    ∀ a : Fin Z.m, GlobalTheory.VB.IsFrame (fun i => GlobalTheory.TanSec.sec Z a (Z.fr a (x i).1 (x i).2)) := by sorry
