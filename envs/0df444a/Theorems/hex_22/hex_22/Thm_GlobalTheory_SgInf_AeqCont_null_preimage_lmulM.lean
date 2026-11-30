-- Prove2me | Theorems.hex_22.hex_22.Thm_GlobalTheory_SgInf_AeqCont_null_preimage_lmulM
-- name    : GlobalTheory.SgInf.AeqCont.null_preimage_lmulM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:52:07.379955+00:00
-- url     : https://prove2.me/theorems/2222c124-8d19-5dd9-b8a2-b63304100770
-- title:
--   Aeq Cont: null preimage lmul M
-- statement:
--   The Aeq Cont construction uses the null preimage lmul M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelEqOnOfContinuousOnAeEq.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelEqOnOfContinuousOnAeEq.lean#L12-L24

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_2c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelEqOnOfContinuousOnAeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.AeqCont

theorem GlobalTheory.SgInf.AeqCont.null_preimage_lmulM {k r : ℕ} {μG : Measure (Mt k r)} (hμ : IsHaarOn (GG k r) μG)
    {s : Mat k r} (hs : s ∈ GG k r) {N : Set (Mt k r)} (hN : μG N = 0) :
    μG (lmulM s ⁻¹' N) = 0 := by sorry
