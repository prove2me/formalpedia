-- Prove2me | Theorems.hex_19.hex_b7.Thm_GlobalTheory_CobEdges_killCompl_formalGroupLawCoboundaryTwo
-- name    : GlobalTheory.CobEdges.killCompl_formalGroupLawCoboundaryTwo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:01:46.55508+00:00
-- url     : https://prove2.me/theorems/19b7cf9d-ce57-5fed-86a5-d42b947274c6
-- title:
--   Cob Edges: kill Compl formal Group Law Coboundary Two
-- statement:
--   The Cob Edges construction uses the kill Compl formal Group Law Coboundary Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L220-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L220-L268

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {Q : Type} [CommRing Q] {d : ℕ}

theorem GlobalTheory.CobEdges.killCompl_formalGroupLawCoboundaryTwo {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) Q} (h0 : ∀ i, constantCoeff (μ i) = 0)
    (hu : op μ (fun i => (X i : MvPowerSeries (Fin d) Q)) (fun _ => 0) = fun i => X i)
    (hu' : op μ (fun _ => 0) (fun i => (X i : MvPowerSeries (Fin d) Q)) = fun i => X i)
    (c : MvPowerSeries (Fin d ⊕ Fin d) Q) (hc : constantCoeff c = 0) :
    killCompl (Function.Embedding.inl : Fin d ↪ Fin d ⊕ (Fin d ⊕ Fin d)) (cob2 μ c) =
        -killCompl Function.Embedding.inl c ∧
      killCompl (e3 d) (cob2 μ c) = killCompl Function.Embedding.inr c := by sorry
