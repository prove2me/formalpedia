-- Prove2me | solution 1 for GlobalTheory.PolDeg.exists_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:32:51.913055+00:00
-- url     : https://prove2.me/submissions/eb359f37-ff69-464a-9eeb-213d879e5de9

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_a7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InhabitedAndRefines

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PolDeg
theorem _root_.solution (k : Type) [Field k] : ∃ Q : Data (PowerSeries k), Nontrivial Q.X :=
  ⟨ofDeg (GlobalTheory.ToricData.arcDataInt k).toPre (GlobalTheory.ToricData.arcDataInt k).tau_bimult, inferInstanceAs (Nontrivial ℤ)⟩
end GlobalTheory.PolDeg
