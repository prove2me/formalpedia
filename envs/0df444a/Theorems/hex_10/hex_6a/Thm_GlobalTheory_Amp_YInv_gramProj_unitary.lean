-- Prove2me | Theorems.hex_10.hex_6a.Thm_GlobalTheory_Amp_YInv_gramProj_unitary
-- name    : GlobalTheory.Amp.YInv.gramProj_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:13:47.171104+00:00
-- url     : https://prove2.me/theorems/106a9958-f196-5bea-a587-c194fa4a5d44
-- title:
--   YInv: gram Proj unitary
-- statement:
--   The YInv construction uses the gram Proj unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L41-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L41-L67

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YInv

theorem GlobalTheory.Amp.YInv.gramProj_unitary {n r : ℕ} (P Q : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (v : Fin r → Fin n → ℂ)
    (κ : Matrix (Fin n) (Fin n) ℂ) (hκ : κ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (h : ∀ p : Fin n → ℂ, WithLp.toLp 2 p ∈ Q ↔ WithLp.toLp 2 (κ *ᵥ p) ∈ P) :
    gramProj Q v = gramProj P (fun a => κ *ᵥ v a) := by sorry
