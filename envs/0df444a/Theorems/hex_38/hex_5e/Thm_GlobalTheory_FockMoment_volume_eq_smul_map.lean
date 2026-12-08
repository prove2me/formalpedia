-- Prove2me | Theorems.hex_38.hex_5e.Thm_GlobalTheory_FockMoment_volume_eq_smul_map
-- name    : GlobalTheory.FockMoment.volume_eq_smul_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:31:09.016531+00:00
-- url     : https://prove2.me/theorems/385e15d4-3994-5088-8ebc-196f15172ec1
-- title:
--   Fock Moment: volume eq smul map
-- statement:
--   The Fock Moment construction uses the volume eq smul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianConjMonomialMomentEqTaylorCoefficient.lean#L41-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianConjMonomialMomentEqTaylorCoefficient.lean#L41-L63

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_ce.hex_c1.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_FockJet
import Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFockLSqLe
import Definitions.hex_99.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianConjMonomialMomentEqTaylorCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockMoment
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.FockMoment.volume_eq_smul_map (r : ι → ℝ) (hr : ∀ τ, 0 < r τ) :
    (volume : Measure (DVar ι a b → ℂ)) =
      ENNReal.ofReal (∏ x : DVar ι a b, r x.1 ^ 2) • (volume : Measure (VCx ι a b)).map (scaleEquiv r hr) := by sorry
