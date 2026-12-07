-- Prove2me | Theorems.hex_06.hex_ac.Thm_GlobalTheory_SiegelDens_im_congr
-- name    : GlobalTheory.SiegelDens.im_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:28:58.498987+00:00
-- url     : https://prove2.me/theorems/06aceb44-19b7-53db-8d82-2c4345277475
-- title:
--   Siegel Dens: im congr
-- statement:
--   The Siegel Dens construction uses the im congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelDensityInvariantAffine.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelDensityInvariantAffine.lean#L21-L27

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelDensityInvariantAffine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_8b.hex_28.Thm_GlobalTheory_TorusCoord_im_congr
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SiegelDens
variable {g : ℕ}

theorem GlobalTheory.SiegelDens.im_congr (A X : Matrix (Fin g) (Fin g) ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((A.map (fun t : ℝ => (t : ℂ)) * τ * (A.map (fun t : ℝ => (t : ℂ)))ᵀ
        + X.map (fun t : ℝ => (t : ℂ))).map fun t => (t.im : ℂ))
      = A.map (fun t : ℝ => (t : ℂ)) * (τ.map fun t => (t.im : ℂ))
        * (A.map (fun t : ℝ => (t : ℂ)))ᵀ := by sorry
