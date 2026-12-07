-- Prove2me | Theorems.hex_30.hex_3a.Thm_GlobalTheory_HeckeSplitAll_Fin_exists_avoid
-- name    : GlobalTheory.HeckeSplitAll.Fin.exists_avoid
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:15:00.965337+00:00
-- url     : https://prove2.me/theorems/303accb0-7561-53b9-b914-8d0b7a258ad0
-- title:
--   Fin: exists avoid
-- statement:
--   The Fin construction uses the exists avoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsFinPartOneMulInvMemHeckeSplitCongruence.lean#L23-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsFinPartOneMulInvMemHeckeSplitCongruence.lean#L23-L56

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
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

theorem GlobalTheory.HeckeSplitAll.Fin.exists_avoid (c : 𝓞 E ≃+* 𝓞 E) (hc : ∀ x, c (c x) = x) (δ : 𝓞 E) (hδ : c δ ≠ δ) (M : ℕ) (hM : 0 < M)
    (y₀ : 𝓞 E) : ∃ t : 𝓞 E, y₀ + M * t ≠ 0 ∧ ∀ Q : HeightOneSpectrum (𝓞 E), (∀ x ∈ Q.asIdeal, c x ∈ Q.asIdeal) →
      (M : 𝓞 E) ∉ Q.asIdeal → y₀ + M * t ∉ Q.asIdeal := by sorry
