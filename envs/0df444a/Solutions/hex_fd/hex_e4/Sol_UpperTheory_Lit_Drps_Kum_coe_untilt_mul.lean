-- Prove2me | solution 1 for UpperTheory.Lit.Drps.Kum.coe_untilt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:16:41.67698+00:00
-- url     : https://prove2.me/submissions/864c05f0-a1ee-4da1-955e-f5f3b5095fb0

import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_1a.hex_d1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_CoeUntiltIterateLFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Drps UpperTheory.Lit.Drps.Kum
variable {l : ℕ} [Fact l.Prime]
local notation "𝒪" => normInteger ℂ_[l]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[l]) l
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l)
variable {P : Formalism.BasicNotions.LocPrime l} (AI : Formalism.BasicNotions.LocAinf l P)
namespace UpperTheory.Lit.Drps.Kum
theorem _root_.solution (x y : 𝒪♭) :
    ((PreTilt.untilt (x * y) : 𝒪) : ℂ_[l]) = ((PreTilt.untilt x : 𝒪) : ℂ_[l]) * ((PreTilt.untilt y : 𝒪) : ℂ_[l]) := by
  rw [map_mul]; rfl
end UpperTheory.Lit.Drps.Kum
