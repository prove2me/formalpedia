-- Prove2me | Theorems.hex_00.hex_1c.Thm_GlobalTheory_CapUnitary_adj_unit
-- name    : GlobalTheory.CapUnitary.adj_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:37:44.615449+00:00
-- url     : https://prove2.me/theorems/001ca935-73d0-5d1c-9ddd-eb3c34dfd7cb
-- title:
--   Cap Unitary: adj unit
-- statement:
--   The Cap Unitary construction uses the adj unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CayleyEndomorphismsUnitary.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CayleyEndomorphismsUnitary.lean#L23-L33

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_18.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexifiedDerivedActionLieHomGramAdjointStatement
import Definitions.hex_8a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyEndomorphismsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CapUnitary

theorem GlobalTheory.CapUnitary.adj_unit {n : ℕ} (ε : Fin n → Bool) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n) :
    (Qᴴ * PI.UpqRep.Jm ε * Q) * (Q⁻¹ * Matrix.single a b 1 * Q)ᴴ * (Qᴴ * PI.UpqRep.Jm ε * Q)
      = ((Formalism.REAL.sgn ε a b : ℝ) : ℂ) • (Q⁻¹ * Matrix.single b a 1 * Q) := by sorry
