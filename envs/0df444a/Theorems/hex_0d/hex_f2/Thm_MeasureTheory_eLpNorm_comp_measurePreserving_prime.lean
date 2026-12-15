-- Prove2me | Theorems.hex_0d.hex_f2.Thm_MeasureTheory_eLpNorm_comp_measurePreserving_prime
-- name    : MeasureTheory.eLpNorm_comp_measurePreserving_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.013681+00:00
-- url     : https://prove2.me/theorems/0df20c29-e99c-5c80-b248-9a11ea520a40
-- title:
--   L^p seminorm under a measure-preserving map
-- statement:
--   If $f:(\alpha,\mu)\to(\beta,\nu)$ is measure preserving and $g$ is a.e.-measurable for $\nu$, then $$\|g\circ f\|_{L^p(\mu)}=\|g\|_{L^p(\nu)}.$$ (Version with an a.e.-measurability hypothesis; from the Carleson project.)
--
--   **Credit.** This result and its proof come from the Carleson formalisation project (F. van Doorn et al., https://github.com/fpvandoorn/carleson, Apache 2.0), vendored at commit d72f761. It is uploaded here as a dependency of Young's convolution inequality in the formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/MeasureTheory/Function/LpSeminorm/Basic.lean#L60-L63

import Definitions.hex_39.hex_02.Def_Young_Carleson_Data_ENNReal
import Definitions.hex_01.hex_e8.Def_Young_Carleson_ENorm
import Definitions.hex_e8.hex_98.Def_Young_Carleson_Misc
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Group.Pointwise.Bounds

open MeasureTheory Set
open scoped ENNReal
variable {α ε E F G : Type*} {m m0 : MeasurableSpace α} {p : ℝ≥0∞} {q : ℝ} {μ ν : Measure α}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [ENorm ε]
open MeasureTheory
variable {β : Type*} {mβ : MeasurableSpace β} {f : α → β} {g : β → E}

theorem MeasureTheory.eLpNorm_comp_measurePreserving_prime {ν : Measure β} [MeasurableSpace E]
    [OpensMeasurableSpace E] (hg : AEMeasurable g ν) (hf : MeasurePreserving f μ ν) :
    eLpNorm (g ∘ f) p μ = eLpNorm g p ν := by sorry
