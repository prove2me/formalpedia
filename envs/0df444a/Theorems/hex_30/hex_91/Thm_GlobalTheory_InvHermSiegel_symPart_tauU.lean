-- Prove2me | Theorems.hex_30.hex_91.Thm_GlobalTheory_InvHermSiegel_symPart_tauU
-- name    : GlobalTheory.InvHermSiegel.symPart_tauU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:32:44.69753+00:00
-- url     : https://prove2.me/theorems/309199ad-f8a4-5d96-9bca-9603790540a0
-- title:
--   Inv Herm Siegel: sym Part tau U
-- statement:
--   The Inv Herm Siegel construction uses the sym Part tau U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticInvariantHermitianFunction.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticInvariantHermitianFunction.lean#L54-L60

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Definitions.hex_76.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefEqMulTransposeStatement
import Definitions.hex_68.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionFormulaAndDerivativeStatement
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticFixingIWithDerivativeStatement
import Definitions.hex_b8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelDensityInvariantAffineStatement
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticInvariantHermitianFunction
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
open GlobalTheory GlobalTheory.InvHermSiegel

theorem GlobalTheory.InvHermSiegel.symPart_tauU {g : ℕ} (u : symMat g) : symPart (tauU u) = u := by sorry
