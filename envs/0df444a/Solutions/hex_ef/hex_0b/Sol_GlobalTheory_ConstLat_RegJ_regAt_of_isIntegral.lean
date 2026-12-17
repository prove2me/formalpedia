-- Prove2me | solution 1 for GlobalTheory.ConstLat.RegJ.regAt_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:09:24.540566+00:00
-- url     : https://prove2.me/submissions/79b8d276-3f28-49a4-a30b-f2f50cd0d64f

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_45.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLatticeRegularAtP
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.RegJ
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.ConstLat.RegJ
theorem _root_.solution (V : Cover Y) (x : V.X) {f : V.X.functionField} (hf : IsIntegral ℤ f) : RegAt x f := by
  haveI := (V.normal x).2
  exact IsIntegrallyClosed.algebraMap_eq_of_integral (hf.tower_top (A := V.X.presheaf.stalk x))
end GlobalTheory.ConstLat.RegJ
