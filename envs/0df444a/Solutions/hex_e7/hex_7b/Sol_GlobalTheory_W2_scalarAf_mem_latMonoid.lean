-- Prove2me | solution 1 for GlobalTheory.W2.scalarAf_mem_latMonoid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T07:41:07.868278+00:00
-- url     : https://prove2.me/submissions/1c799013-9b9d-4227-8a67-2308d48ebbb7

import Mathlib
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_EqOneOfHeckeEigNeBot
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMonHomIdPow
import Definitions.hex_2f.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NontrivialOfArtinQE
import Definitions.hex_ce.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePowerMapOfTotalSpacesIsPullback
import Definitions.hex_76.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_97.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemOfMemHeckeLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_InvMemLatMonoidOfMemAwaySupp
import Theorems.hex_78.hex_3c.Thm_GlobalTheory_W2_smul_mem_laHat
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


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
open GlobalTheory GlobalTheory.W2
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.HodgeCoh
open GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.HeckeCorr
open scoped TensorProduct
variable {G₀ : GDatum} {R : Type} [CommRing R] [Algebra ℚ R]
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} (L : Link D G) {gb : GBase D.toG R}
namespace GlobalTheory.W2
theorem _root_.solution {a : (AfP p)ˣ} (ha : IsIntAf (a : AfP p)) : scalarAf G a ∈ latMonoid L := fun v hv => by
  rw [actG_scalarAf]; exact smul_mem_laHat ha hv
end GlobalTheory.W2
