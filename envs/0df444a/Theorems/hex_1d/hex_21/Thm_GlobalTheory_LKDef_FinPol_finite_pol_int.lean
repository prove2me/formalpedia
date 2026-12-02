-- Prove2me | Theorems.hex_1d.hex_21.Thm_GlobalTheory_LKDef_FinPol_finite_pol_int
-- name    : GlobalTheory.LKDef.FinPol.finite_pol_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:26:45.736279+00:00
-- url     : https://prove2.me/theorems/1d219de6-8282-56ab-979d-225eb4a1049d
-- title:
--   Fin Pol: finite pol int
-- statement:
--   The Fin Pol construction uses the finite pol int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMinpolyDefinitePairsTermNeZero.lean#L208-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMinpolyDefinitePairsTermNeZero.lean#L208-L258

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassesFixedGammaIrr
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpairEigenRootNormSq
import Definitions.hex_bb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinpolyDefinitePairsTermNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.FinPol
open GlobalTheory.LKMid.Northcott
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKDef.FinPol.finite_pol_int (G : HTGroup p) (N : ℕ) (hN : 0 < N) :
    {P0 : Polynomial G.F | ∃ P : DPair G, P.pol = P0 ∧
      IsIntegral ℤ ((N : ℤ) • (P.γ : G.C)) ∧ IsIntegral ℤ ((N : ℤ) • ((P.γ⁻¹ : G.Cˣ) : G.C))}.Finite := by sorry
