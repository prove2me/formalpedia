-- Prove2me | solution 1 for GlobalTheory.T.mInt_eq_difference_potential_measures
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:35:19.69549+00:00
-- url     : https://prove2.me/submissions/b81e53a9-e62d-48c9-b9ce-f67c84f0b3fb

import Mathlib
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqDifferencePotentialMeasures
import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_94.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqDifferencePotentialMeasuresStatement
import Theorems.hex_50.hex_90.Thm_GlobalTheory_Mean4O_CoverInt_mInt_eq_potMeas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (a : Fin (M.n + 1)) (P : LocPot (M.X a)), IsPotential (M.A a) P → ∀ g : M.X a → ℝ, Continuous g → mInt (M.A a) (fun _ => P) g = ∫ x, g x ∂(potMeas I P 1) - ∫ x, g x ∂(potMeas I P (-1)) := by
  first | exact @GlobalTheory.Mean4O.CoverInt.mInt_eq_potMeas | exact GlobalTheory.Mean4O.CoverInt.mInt_eq_potMeas | (intros; apply GlobalTheory.Mean4O.CoverInt.mInt_eq_potMeas <;> assumption)
end _root_.GlobalTheory.T
