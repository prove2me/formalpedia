-- Prove2me | Theorems.hex_1c.hex_15.Thm_GlobalTheory_T_invariance_rational_to_real_symplectic
-- name    : GlobalTheory.T.invariance_rational_to_real_symplectic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:30:43.597817+00:00
-- url     : https://prove2.me/theorems/1c15ee3f-030d-562b-9f05-89d700cd0b82
-- title:
--   T: invariance rational to real symplectic
-- statement:
--   The T construction uses the invariance rational to real symplectic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvarianceRationalToRealSymplecticStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvarianceRationalToRealSymplecticStatement.lean#L14-L15

import Mathlib
import Definitions.hex_e1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvarianceRationalToRealSymplectic
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_f1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvarianceRationalToRealSymplecticStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.invariance_rational_to_real_symplectic : ∀ (g : ℕ) (F : symMat g → symMat g → Ext (1 + 1)), IsHermFun g F → (∀ γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g, (∀ i l, ∃ r : ℚ, γ.mat i l = r) → IsInvFun F γ) → ∀ γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g, IsInvFun F γ := by sorry
