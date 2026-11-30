-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__c3sub_num_0e6da849029f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:16:10.98008+00:00
-- url     : https://prove2.me/submissions/966b4092-49cf-45f0-8919-c23c0e6d6d0e

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Theorems.hex_f2.hex_1c.Thm_P2M_Formalism_MainNotions_BridgeLemma__log_two_factor_nonneg_ab3f39405dbc
import Theorems.hex_87.hex_b2.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_log_le_cF_3bd871744c3b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (k f s : ℕ) (A1 De NT Xi : ℝ) (n : Fin 4 → ℕ) (hn : ∀ i, 1 ≤ n i)
    (hprod : ((∏ i, n i : ℕ) : ℝ) ≤ De) (hf : 1 ≤ f) (hA : 0 ≤ A1) (hNT : 1 ≤ NT) (hXi : 0 ≤ Xi) :
    ((n 1 : ℝ) ^ ((k : ℝ) + lg2f f) * ((n 2 : ℝ) ^ ((k : ℝ) + lg2f f) * (n 3 : ℝ) ^ ((k : ℝ) + lg2f f))) *
        (((n 0 : ℝ) / NT) ^ k * ((n 0 : ℝ) * NT) ^ (A1 * s + A1 * Real.log f) * Xi) ≤
      (De / NT) ^ k * (De * NT) ^ (A1 * ((s : ℝ) + cF f)) * De ^ (cF f) * Xi := by
  have hf' : (1:ℝ) ≤ f := by exact_mod_cast hf
  have h0 : (1:ℝ) ≤ (n 0 : ℝ) := by exact_mod_cast hn 0
  have h1 : (1:ℝ) ≤ (n 1 : ℝ) := by exact_mod_cast hn 1
  have h2 : (1:ℝ) ≤ (n 2 : ℝ) := by exact_mod_cast hn 2
  have h3 : (1:ℝ) ≤ (n 3 : ℝ) := by exact_mod_cast hn 3
  have hg : 0 ≤ lg2f f := log_two_factor_nonneg f hf
  have hlog : Real.log f ≤ cF f := c3sub_log_le_cF f hf
  have hc : cF f = 1 + lg2f f := by
    unfold cF
    rfl
  have hNT0 : (0:ℝ) < NT := by linarith
  have hM1 : (1:ℝ) ≤ (n 1 : ℝ) * (n 2 : ℝ) * (n 3 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hP : (n 0 : ℝ) * ((n 1 : ℝ) * (n 2 : ℝ) * (n 3 : ℝ)) ≤ De := by
    have hp := hprod
    rw [Fin.prod_univ_four] at hp
    push_cast at hp
    linarith
  have hsplit : (n 1 : ℝ) ^ ((k : ℝ) + lg2f f) * ((n 2 : ℝ) ^ ((k : ℝ) + lg2f f) * (n 3 : ℝ) ^ ((k : ℝ) + lg2f f))
      = ((n 1 : ℝ) * (n 2 : ℝ) * (n 3 : ℝ)) ^ k * ((n 1 : ℝ) * (n 2 : ℝ) * (n 3 : ℝ)) ^ (lg2f f) := by
    have hx : (0:ℝ) < (n 1 : ℝ) * (n 2 : ℝ) * (n 3 : ℝ) := by linarith
    have h12 : (0:ℝ) ≤ (n 1 : ℝ) * (n 2 : ℝ) := by positivity
    have h3' : (0:ℝ) ≤ (n 3 : ℝ) := by positivity
    have h1' : (0:ℝ) ≤ (n 1 : ℝ) := by positivity
    have h2' : (0:ℝ) ≤ (n 2 : ℝ) := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_add hx, Real.mul_rpow h12 h3', Real.mul_rpow h1' h2']
    ring
  rw [hsplit]
  generalize (n 0 : ℝ) = a0 at h0 hP ⊢
  generalize (n 1 : ℝ) * (n 2 : ℝ) * (n 3 : ℝ) = Mv at hM1 hP ⊢
  have hMv0 : 0 ≤ Mv := by linarith
  have ha0De : a0 ≤ De := by nlinarith
  have hMvDe : Mv ≤ De := by nlinarith
  have hDe1 : 1 ≤ De := le_trans h0 ha0De
  have he0 : 0 ≤ A1 * (s:ℝ) + A1 * Real.log f :=
    add_nonneg (mul_nonneg hA (Nat.cast_nonneg _)) (mul_nonneg hA (Real.log_nonneg hf'))
  have he : A1 * (s:ℝ) + A1 * Real.log f ≤ A1 * ((s:ℝ) + cF f) := by
    have hm := mul_le_mul_of_nonneg_left hlog hA
    have e : A1 * ((s:ℝ) + cF f) = A1 * s + A1 * cF f := by ring
    rw [e]
    linarith
  have hB1 : (a0 * Mv / NT) ^ k ≤ (De / NT) ^ k := by
    apply pow_le_pow_left₀ (div_nonneg (by nlinarith) hNT0.le)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hP (inv_nonneg.mpr hNT0.le)
  have hB2 : Mv ^ lg2f f ≤ De ^ cF f :=
    le_trans (Real.rpow_le_rpow hMv0 hMvDe hg)
      (Real.rpow_le_rpow_of_exponent_le hDe1 (by rw [hc]; linarith))
  have hB3 : (a0 * NT) ^ (A1 * (s:ℝ) + A1 * Real.log f) ≤ (De * NT) ^ (A1 * ((s:ℝ) + cF f)) :=
    le_trans (Real.rpow_le_rpow (by nlinarith) (mul_le_mul_of_nonneg_right ha0De hNT0.le) he0)
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith) he)
  have hrw : Mv ^ k * Mv ^ lg2f f * ((a0 / NT) ^ k * (a0 * NT) ^ (A1 * (s:ℝ) + A1 * Real.log f) * Xi)
      = (a0 * Mv / NT) ^ k * (Mv ^ lg2f f * ((a0 * NT) ^ (A1 * (s:ℝ) + A1 * Real.log f) * Xi)) := by
    ring
  rw [hrw]
  calc (a0 * Mv / NT) ^ k * (Mv ^ lg2f f * ((a0 * NT) ^ (A1 * (s:ℝ) + A1 * Real.log f) * Xi))
      ≤ (De / NT) ^ k * (De ^ cF f * ((De * NT) ^ (A1 * ((s:ℝ) + cF f)) * Xi)) := by
        refine mul_le_mul hB1 ?_ ?_ (pow_nonneg (div_nonneg (by linarith) hNT0.le) k)
        · refine mul_le_mul hB2 (mul_le_mul_of_nonneg_right hB3 hXi) ?_ (Real.rpow_nonneg (by linarith) _)
          exact mul_nonneg (Real.rpow_nonneg (by nlinarith) _) hXi
        · exact mul_nonneg (Real.rpow_nonneg hMv0 _) (mul_nonneg (Real.rpow_nonneg (by nlinarith) _) hXi)
    _ = (De / NT) ^ k * (De * NT) ^ (A1 * ((s:ℝ) + cF f)) * De ^ cF f * Xi := by ring
end Formalism.MainNotions.BridgeLemma₂
