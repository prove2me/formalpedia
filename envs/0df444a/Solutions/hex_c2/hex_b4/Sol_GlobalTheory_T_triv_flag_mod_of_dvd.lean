-- Prove2me | solution 1 for GlobalTheory.T.triv_flag_mod_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:31:10.369492+00:00
-- url     : https://prove2.me/submissions/1c87ce1e-ad0d-43c1-ae1c-22f1c0fcade5

import Mathlib
import Definitions.hex_93.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TrivFlagModOfDvd
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_28.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TrivFlagModOfDvdStatement
import Theorems.hex_46.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_HT_trivFlagMod_of_dvd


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (o : Type) [CommRing o] (Ω : Type) [Field Ω] [Algebra o Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (ϖ ϖ' : o) (N : ℕ) (b : Fin N → K → ℤ), ϖ' ∣ ϖ → Num.TrivFlagMod o ϖ y N b → Num.TrivFlagMod o ϖ' y N b := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.trivFlagMod_of_dvd | exact GlobalTheory.CompanionTheory.Ar.HT.trivFlagMod_of_dvd | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.trivFlagMod_of_dvd <;> assumption)
end _root_.GlobalTheory.T
