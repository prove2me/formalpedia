-- Prove2me | solution 1 for GlobalTheory.T.p_integral_regular_on_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:45:14.936485+00:00
-- url     : https://prove2.me/submissions/b663aebd-1743-4c6b-8b8e-001811e3b672

import Mathlib
import Definitions.hex_8e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PIntegralRegularOnCover
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_aa.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PIntegralRegularOnCoverStatement
import Theorems.hex_f1.hex_9d.Thm_GlobalTheory_LatChain_regAt_of_pInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (p : ℕ), p.Prime → ∀ (f : V.X.functionField), PInt p f → ∀ x : V.X, Ov p x → RegAt x f := by
  first | exact @GlobalTheory.LatChain.regAt_of_pInt | exact GlobalTheory.LatChain.regAt_of_pInt | (intros; apply GlobalTheory.LatChain.regAt_of_pInt <;> assumption)
end _root_.GlobalTheory.T
