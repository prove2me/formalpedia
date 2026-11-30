-- Prove2me | Theorems.hex_04.hex_bc.Thm_GlobalTheory_RigNorm_pull_rel
-- name    : GlobalTheory.RigNorm.pull_rel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:07:23.084811+00:00
-- url     : https://prove2.me/theorems/04bcc11c-26e1-54dd-b843-2c2006d4afb1
-- title:
--   Rig Norm: pull rel
-- statement:
--   The Rig Norm construction uses the pull rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L123-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L123-L133

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLineBundlePowerIsoGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
open GlobalTheory GlobalTheory.RigNorm
open Opposite TopologicalSpace

theorem GlobalTheory.RigNorm.pull_rel {X Y : Scheme.{0}} (L : LB X) (φ : Y ⟶ X) (e : LB.Gen (L.pull φ)) (he : e.IsGen)
    (s : ∀ i : L.ι, Γ(Y, LB.wchart L (fun _ : PUnit => φ) (fun _ => i))ˣ) (hs : s = fun i => e.s (fun _ => i))
    (i j : L.ι) :
    (Y.presheaf.map (homOfLE (inf_le_left : LB.wchart L (fun _ : PUnit => φ) (fun _ => i) ⊓
      LB.wchart L (fun _ : PUnit => φ) (fun _ => j) ≤ LB.wchart L (fun _ : PUnit => φ) (fun _ => i))).op).hom (s i).val =
    (Y.presheaf.map (homOfLE (pull_inf_le L φ i j)).op).hom ((φ.app _).hom (L.g i j).val) *
    (Y.presheaf.map (homOfLE (inf_le_right : LB.wchart L (fun _ : PUnit => φ) (fun _ => i) ⊓
      LB.wchart L (fun _ : PUnit => φ) (fun _ => j) ≤ LB.wchart L (fun _ : PUnit => φ) (fun _ => j))).op).hom (s j).val := by sorry
