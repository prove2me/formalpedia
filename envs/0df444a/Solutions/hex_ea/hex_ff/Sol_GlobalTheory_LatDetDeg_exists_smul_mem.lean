-- Prove2me | solution 1 for GlobalTheory.LatDetDeg.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:57:16.997932+00:00
-- url     : https://prove2.me/submissions/969cd66c-ec51-439d-a688-eff2aa18232d

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_c0.hex_d2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LcvBasis
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatDetDeg
open NumberField IsDedekindDomain Module Formalism.BasicNotions GlobalTheory.FlatLine
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.LatDetDeg
theorem _root_.solution {L : Submodule (𝓞 K) (Fin n → K)} {m : ℕ} {u : Fin m → Fin n → K}
    (hu : ∀ i, u i ∈ Submodule.span K (L : Set (Fin n → K))) : ∃ t : 𝓞 K, t ≠ 0 ∧ ∀ i, t • u i ∈ L := by
  classical
  have h1 : ∀ i, ∃ s : 𝓞 K, s ≠ 0 ∧ s • u i ∈ L := by
    intro i
    obtain ⟨s, hs⟩ := multiple_mem_span_of_mem_localization_span (𝓞 K)⁰ K (L : Set (Fin n → K)) (u i) (hu i)
    rw [Submodule.span_eq] at hs
    exact ⟨s, nonZeroDivisors.ne_zero s.2, hs⟩
  choose s hs hsu using h1
  refine ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ ↦ hs i, fun i ↦ ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm, mul_smul]
  exact L.smul_mem _ (hsu i)
end GlobalTheory.LatDetDeg
