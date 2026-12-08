-- Prove2me | Theorems.hex_08.hex_ce.Thm_GlobalTheory_HeckeSplitAll_Fin_approx_int
-- name    : GlobalTheory.HeckeSplitAll.Fin.approx_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:14:44.583877+00:00
-- url     : https://prove2.me/theorems/08cec6e9-ab58-5117-9c3d-4c1c9d9f8416
-- title:
--   Fin: approx int
-- statement:
--   The Fin construction uses the approx int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsFinPartOneMulInvMemHeckeSplitCongruence.lean#L116-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsFinPartOneMulInvMemHeckeSplitCongruence.lean#L116-L153

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Fin
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.HeckeSplitAll.Fin.approx_int (c : 𝓞 E ≃+* 𝓞 E) (hc : ∀ x, c (c x) = x) (δ : 𝓞 E) (hδ : c δ ≠ δ) (N : ℕ) (hN : 0 < N)
    (s s' : FiniteAdeleRing (𝓞 E) E) (h : s * s' = 1) (hs : ∀ Q, Valued.v (s Q) ≤ 1) :
    ∃ y : E, y ≠ 0 ∧ ∃ B : Set (HeightOneSpectrum (𝓞 E)), B.Finite ∧
      (∀ Q ∈ B, ¬ ∀ x ∈ Q.asIdeal, c x ∈ Q.asIdeal) ∧
      ∀ Q ∉ B, Valued.v (s Q * (algebraMap E (Q.adicCompletion E) y)⁻¹) = 1 ∧
        Valued.v (s Q * (algebraMap E (Q.adicCompletion E) y)⁻¹ - 1) ≤ Valued.v (N : Q.adicCompletion E) := by sorry
