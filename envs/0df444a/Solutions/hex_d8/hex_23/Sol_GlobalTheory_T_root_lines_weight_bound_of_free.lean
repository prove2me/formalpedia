-- Prove2me | solution 1 for GlobalTheory.T.root_lines_weight_bound_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:55:00.397803+00:00
-- url     : https://prove2.me/submissions/92375363-47d9-46e3-b74f-951e533cc171

import Mathlib
import Definitions.hex_1e.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesWeightBoundOfFree
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_18.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesWeightBoundOfFreeStatement
import Theorems.hex_b8.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_HT_rootModel_nefAt_of_hodgeCpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
set_option maxHeartbeats 1000000
theorem _root_.solution : FarguesHodgeTate → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [Fintype (_root_.GlobalTheory.CompanionTheory.Ar.CMType H)] (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (M : Top.RootModel (_root_.GlobalTheory.CompanionTheory.Ar.CMType H) (D.p + D.q)) (𝔐 : HodgeCpt Y S M.y) (Fl : 𝔐.Flag) (e : _root_.GlobalTheory.CompanionTheory.Ar.CMType H × Fin (D.p + D.q) → M.Ω) (p : ℕ), p ∈ S → HTFree 𝔐 p → Fl.RootLines M.xdeg e → ∀ mu : Top.Wt (_root_.GlobalTheory.CompanionTheory.Ar.CMType H) (D.p + D.q), Top.Dominant mu → M.NefAt p mu 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.rootModel_nefAt_of_hodgeCpt | exact GlobalTheory.CompanionTheory.Ar.HT.rootModel_nefAt_of_hodgeCpt | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.rootModel_nefAt_of_hodgeCpt <;> assumption)
