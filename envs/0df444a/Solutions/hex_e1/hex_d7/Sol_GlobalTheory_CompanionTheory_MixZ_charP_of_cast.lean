-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.charP_of_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:05.09839+00:00
-- url     : https://prove2.me/submissions/38ef8d8e-97a8-4090-aea1-d49849c96a6e

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_be.hex_b4.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_IsClosedImmersionLift
import Definitions.hex_24.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightEqOfFullIntersectionSystem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog HermLine IsSmoothHerm IsHorizontal divSupp multAt geoNum charOf ptsIntegral
  IsIntersectionFamily IntersectionSystem IsFullIntersectionSystem)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat RatRStatement)
open GlobalTheory.CompanionTheory.MPDict
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
namespace GlobalTheory.CompanionTheory.MixZ
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {p : ℕ} (hp : p.Prime) (h : (p : R) = 0) : CharP R p := by
  obtain ⟨ℓ, hℓ⟩ := CharP.exists R
  rcases (Nat.dvd_prime hp).1 ((CharP.cast_eq_zero_iff R ℓ p).1 h) with rfl | rfl
  · exact absurd ((Nat.cast_one (R := R)).symm.trans ((CharP.cast_eq_zero_iff R 1 1).2 dvd_rfl)) one_ne_zero
  · exact hℓ
end GlobalTheory.CompanionTheory.MixZ
