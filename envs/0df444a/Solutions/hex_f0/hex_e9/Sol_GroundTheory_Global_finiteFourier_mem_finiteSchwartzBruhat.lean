-- Prove2me | solution 1 for GroundTheory.Global.finiteFourier_mem_finiteSchwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:59:01.252164+00:00
-- url     : https://prove2.me/submissions/f444cfef-2b1d-42ce-be95-5304ff42feca

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Theorems.hex_a4.hex_38.Thm_GroundTheory_Global_finiteSchwartzBruhat_eq_span
import Theorems.hex_87.hex_c6.Thm_GroundTheory_Global_integrable_of_mem_finiteSchwartzBruhat
import Theorems.hex_f8.hex_38.Thm_GroundTheory_Global_finiteFourier_add
import Theorems.hex_a1.hex_e6.Thm_GroundTheory_Global_finiteFourier_smul
import Theorems.hex_b1.hex_6c.Thm_GroundTheory_Global_finiteFourier_zero
import Theorems.hex_89.hex_63.Thm_GroundTheory_Global_finiteFourier_cosetIndicator
import Theorems.hex_d3.hex_82.Thm_GroundTheory_Global_finiteAdelicChar_mul_indicator_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {f : 𝔸ᶠ[K] → ℂ}
    (hf : f ∈ finiteSchwartzBruhat K) : finiteFourier K f ∈ finiteSchwartzBruhat K := by
  rw [finiteSchwartzBruhat_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨I, a⟩, rfl⟩ := hg
    have : finiteFourier K (cosetIndicator I a) =
        ((finiteAdeleMeasure K (idealFiniteAdeles I)).toReal : ℂ) •
          fun y ↦ (finiteAdelicChar K (a * y) : ℂ) *
            (idealFiniteAdeles (traceDualIdeal K I) : Set 𝔸ᶠ[K]).indicator 1 y := by
      funext y
      rw [finiteFourier_cosetIndicator, Pi.smul_apply, smul_eq_mul]
    rw [this]
    exact Submodule.smul_mem _ _ (finiteAdelicChar_mul_indicator_mem a _)
  | zero => rw [finiteFourier_zero]; exact zero_mem _
  | add g h hg hh ihg ihh =>
    rw [← finiteSchwartzBruhat_eq_span] at hg hh
    rw [finiteFourier_add (integrable_of_mem_finiteSchwartzBruhat hg)
      (integrable_of_mem_finiteSchwartzBruhat hh)]
    exact add_mem ihg ihh
  | smul c g _ ih =>
    rw [finiteFourier_smul]
    exact Submodule.smul_mem _ c ih
end GroundTheory.Global
