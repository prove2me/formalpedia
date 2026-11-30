-- Prove2me | solution 1 for PI.AmpOrbQuot.rs_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:05:02.623562+00:00
-- url     : https://prove2.me/submissions/ee9f3834-1c51-423c-97b5-9ebf409ede1b

import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
import Theorems.hex_03.hex_be.Thm_PI_AmpOrbQuot_rs_emb
import Theorems.hex_99.hex_1b.Thm_PI_AmpOrbQuot_rs_back
import Theorems.hex_71.hex_8c.Thm_PI_AmpOrbQuot_rs_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} {μR : Measure (Mt k r)}
namespace PI.AmpOrbQuot
theorem _root_.solution [Fact (g ∈ UH (Hpk k r))] (hμ : IsHaarOn (RStab k r g) μR) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      μR.comap (Subtype.val : RT k r g → Mt k r) = c • (haar : Measure (RT k r g)) := by
  obtain ⟨hσ, h0, hc, hinv⟩ := hμ
  have hback := rs_back hc
  haveI : SigmaFinite (μR.comap (Subtype.val : RT k r g → Mt k r)) :=
    SigmaFinite.of_map _ (rs_emb g).measurable.aemeasurable (by rw [hback]; exact hσ)
  haveI : IsMulLeftInvariant (μR.comap (Subtype.val : RT k r g → Mt k r)) := rs_inv hc hinv
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : RT k r g)
  have hK0 : (haar : Measure (RT k r g)) K ≠ 0 := (measure_pos_of_mem_nhds haar hK1).ne'
  have hKt : (haar : Measure (RT k r g)) K ≠ ⊤ := hK.measure_lt_top.ne
  have heq := measure_eq_div_smul (μ' := μR.comap (Subtype.val : RT k r g → Mt k r))
    (ν' := (haar : Measure (RT k r g))) hK0 hKt
  refine ⟨_, ?_, ?_, heq⟩
  · intro hz
    rw [hz, zero_smul] at heq
    apply h0
    rw [← hback, heq, Measure.map_zero]
  · intro ht
    rw [ht] at heq
    set ν := μR.comap (Subtype.val : RT k r g → Mt k r) with hνdef
    obtain ⟨n, hn⟩ : ∃ n, (haar : Measure (RT k r g)) (spanningSets ν n) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have hU : (haar : Measure (RT k r g)) (⋃ n, spanningSets ν n) = 0 := measure_iUnion_null hcon
      rw [iUnion_spanningSets] at hU
      exact isOpen_univ.measure_ne_zero haar Set.univ_nonempty hU
    have h2 : ν (spanningSets ν n) = ((⊤ : ℝ≥0∞) • (haar : Measure (RT k r g))) (spanningSets ν n) := by
      rw [← heq]
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.top_mul hn] at h2
    exact (measure_spanningSets_lt_top ν n).ne h2
end PI.AmpOrbQuot
