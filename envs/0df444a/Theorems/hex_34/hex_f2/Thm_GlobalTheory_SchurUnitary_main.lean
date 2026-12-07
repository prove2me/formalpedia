-- Prove2me | Theorems.hex_34.hex_f2.Thm_GlobalTheory_SchurUnitary_main
-- name    : GlobalTheory.SchurUnitary.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:28:54.60564+00:00
-- url     : https://prove2.me/theorems/34f2db87-8942-5ee9-bd42-e84d1de7e73f
-- title:
--   Schur Unitary: main
-- statement:
--   The Schur Unitary construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticFixingIWithDerivative.lean#L100-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticFixingIWithDerivative.lean#L100-L136

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Definitions.hex_eb.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticFixingIWithDerivative
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_PowKernel_main
import Theorems.hex_97.hex_53.Thm_GlobalTheory_PowMap_main
import Theorems.hex_28.hex_7d.Thm_GlobalTheory_PsiWZeroProd_main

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
noncomputable section
open GlobalTheory GlobalTheory.SchurUnitary
variable {g : ℕ}

theorem GlobalTheory.SchurUnitary.main : ∀ (g : ℕ) (k : Matrix.unitaryGroup (Fin g) ℂ), ∃ γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g, actB γ (symPart (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) = symPart (Complex.I • 1) ∧ ∀ v : symMat g, fderiv ℂ (actB γ) (symPart (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) v = symPart (k.1 * tauU v * k.1ᵀ) := by sorry
