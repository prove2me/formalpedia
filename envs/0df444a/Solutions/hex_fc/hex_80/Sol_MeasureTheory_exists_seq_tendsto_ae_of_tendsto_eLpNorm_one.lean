-- Prove2me | solution 1 for MeasureTheory.exists_seq_tendsto_ae_of_tendsto_eLpNorm_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:17.744274+00:00
-- url     : https://prove2.me/submissions/6bccfe6c-aac1-4eb9-93cc-7bd2b42ce84f

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq

set_option autoImplicit false
open Filter
open MeasureTheory
variable {α E : Type*} {m : MeasurableSpace α} {mu : Measure α}
namespace MeasureTheory
theorem _root_.solution
    [NormedAddCommGroup E] {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) mu)
    (hg : AEStronglyMeasurable g mu)
    (hfg : Tendsto (fun n => eLpNorm (f n - g) (1 : ENNReal) mu) atTop (nhds 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂mu, Tendsto (fun i => f (ns i) x) atTop (nhds (g x)) := by
  have h_in_measure : TendstoInMeasure mu f atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := (1 : ENNReal)) (by simp) hf hg hfg
  exact h_in_measure.exists_seq_tendsto_ae
end MeasureTheory
