-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.tops_BC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:05:09.307323+00:00
-- url     : https://prove2.me/submissions/20487794-b875-417b-a9b4-4da602b0b800

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_bf.hex_47.Thm_Formalism_MainNotions_OrbitPlaces_sum_orbBC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (p : ℕ) (R : Finset (Pl D)) (hR : IsReps D p R) :
    ∑ r ∈ R.filter (fun r => r ∉ kindA D p), (topsOrb D p r : ℝ) = ((topsBC D p).card : ℝ) := by
  have h := sum_orbBC p (fun z => if IsTopPl D z then (1 : ℝ) else 0) R hR
  have e1 : ∀ r : Pl D, (topsOrb D p r : ℝ) = ∑ s : ZMod (nP D p), (if IsTopPl D (orbMap D p r s) then (1 : ℝ) else 0) := by
    intro r; unfold topsOrb; rw [Finset.card_filter]; push_cast; rfl
  have e2 : ((topsBC D p).card : ℝ) = ∑ z ∈ kindBC D p, (if IsTopPl D z then (1 : ℝ) else 0) := by
    unfold topsBC; rw [Finset.card_filter]; push_cast; rfl
  rw [e2, ← h]
  exact Finset.sum_congr rfl fun r _ => e1 r
end Formalism.MainNotions.OrbitPlaces
