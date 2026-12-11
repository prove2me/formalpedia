-- Prove2me | Theorems.hex_16.hex_be.Thm_GlobalTheory_DefiniteRealZeta_integral_mul_conj_ne_zero
-- name    : GlobalTheory.DefiniteRealZeta.integral_mul_conj_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:06:41.012472+00:00
-- url     : https://prove2.me/theorems/16beae42-1a0d-5e81-94a5-2f2f0e22c962
-- title:
--   Definite Real Zeta: integral mul conj ne zero
-- statement:
--   The Definite Real Zeta construction uses the integral mul conj ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleDoublingPeriodSecond.lean#L134-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleDoublingPeriodSecond.lean#L134-L161

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_a9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFiniteDimensional
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDoublingPeriodSecond
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open GlobalTheory GlobalTheory.DefiniteRealZeta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.DefiniteRealZeta.integral_mul_conj_ne_zero {κ : Type} [Fintype κ] [mA : MeasurableSpace (κ → AF F)] [hb : BorelSpace (κ → AF F)]
    (m : Measure (κ → AF F)) (hm : m.IsAddHaarMeasure) {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) (h0 : Φ ≠ 0) :
    ∫ x, Φ x * starRingEnd ℂ (Φ x) ∂m ≠ 0 := by sorry
