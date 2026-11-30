-- Prove2me | solution 1 for GlobalTheory.AdmissibleDegree.admissibleDegree_count_at_parameter_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:58:07.457686+00:00
-- url     : https://prove2.me/submissions/793b6143-2fc7-4c35-bdbd-14e7bb5aa38d

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_a6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuAbsPlaceFine
import Definitions.hex_97.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LossBoundNonneg
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDegreeCountAlongFamily
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_20.hex_b8.Thm_GlobalTheory_FockDegreeFine_degree_fine
import Theorems.hex_e1.hex_9d.Thm_GlobalTheory_HCEntries_one_le_k
import Theorems.hex_ab.hex_3d.Thm_GlobalTheory_HCEntries_one_le_letterBlockLength
import Theorems.hex_c3.hex_c4.Thm_GlobalTheory_HCEntries_wj_bounds
import Theorems.hex_2b.hex_94.Thm_GlobalTheory_LossItemsCompare_cube_le_eta
import Theorems.hex_39.hex_94.Thm_P2M_GlobalTheory_HCEntries_b__pos_37a30989fb9b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.AdmissibleDegree
open Formalism.MainNotions.G GlobalTheory.IndefiniteRowSideFullHecke.LevelLossDegreeBounds
namespace GlobalTheory.AdmissibleDegree
theorem _root_.solution {D : D7} (L : SizeData₂ D) (h : SizesAt L) (P : ParameterChoice' D L) (hK : KapDef D) (hx : 2 ≤ L.sc.x) :
    Formalism.MainNotions.WeightDegreeSizes.DegreeCountBound D L 40 := by
  intro u j hj
  obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
  have hf := GlobalTheory.FockDegreeFine.degree_fine L h P hK hx u j hj
  have w0 : ∀ τ, 0 ≤ wj D j τ := fun τ => (GlobalTheory.HCEntries.wj_bounds h hx j j1 j2 τ).1
  have s0 : 0 ≤ sizeOffTops D j := by
    unfold sizeOffTops; exact Finset.sum_nonneg fun τ _ => w0 τ
  have s1 : sizeOffTops D j ≤ ∑ τ : D.what₂.Tau, wj D j τ := by
    unfold sizeOffTops
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun τ _ _ => w0 τ
  have hc := GlobalTheory.LossItemsCompare.cube_le_eta P
  have hm : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (by have := D.R.two_le_m; omega : 1 ≤ D.R.m)
  have ht : (1 : ℝ) ≤ D.R.t := GlobalTheory.HCEntries.one_le_letterBlockLength D
  have hk : (1 : ℝ) ≤ D.R.k := GlobalTheory.HCEntries.one_le_k D
  have he := L.etaSz_pos
  have hS := L.Sc_pos
  have hN0 : (0 : ℝ) ≤ D.R.N D.R.m := Nat.cast_nonneg _
  have hNm : Nm D = (D.R.N D.R.m : ℝ) := rfl
  have hN2 : (D.R.N D.R.m : ℝ) ^ 2 ≤ (D.R.m : ℝ) * D.R.t * L.etaSz := by
    have a1 : (D.R.N D.R.m : ℝ) ^ 2 ≤ 4 * (D.R.N D.R.m : ℝ) ^ 3 + 6 := by
      rcases le_total (D.R.N D.R.m : ℝ) 1 with hN1 | hN1
      · nlinarith [pow_nonneg hN0 3]
      · nlinarith [pow_nonneg hN0 2]
    have a2 : L.etaSz ≤ (D.R.m : ℝ) * D.R.t * L.etaSz := by
      have : (1 : ℝ) ≤ (D.R.m : ℝ) * D.R.t := by nlinarith
      nlinarith
    linarith
  have hf0 : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have hc0 : 0 ≤ (D.host.TT.card : ℝ) * L.sc.b' / L.sc.x :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (GlobalTheory.HCEntries.b'_pos L).le) (by linarith)
  have hkN : 0 ≤ (D.R.k : ℝ) * Nm D := by rw [hNm]; positivity
  have hdeg : degErr L ≤ 2 * ((D.R.f : ℝ) * ((D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * D.R.t * L.etaSz + (D.R.k : ℝ) * Nm D) +
      (D.host.TT.card : ℝ) * L.sc.b' / L.sc.x) := by
    unfold degErr
    have : (D.R.f : ℝ) * ((D.R.k : ℝ) * L.Sc + Nm D ^ 2 + (D.R.m : ℝ) * (D.R.t : ℝ) * L.etaSz) ≤
        2 * ((D.R.f : ℝ) * ((D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * D.R.t * L.etaSz + (D.R.k : ℝ) * Nm D)) := by
      rw [hNm] at hkN ⊢
      have hkS : 0 ≤ (D.R.k : ℝ) * L.Sc := by positivity
      have := mul_le_mul_of_nonneg_left (show (D.R.k : ℝ) * L.Sc + (D.R.N D.R.m : ℝ) ^ 2 + (D.R.m : ℝ) * D.R.t * L.etaSz ≤
        2 * ((D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * D.R.t * L.etaSz + (D.R.k : ℝ) * (D.R.N D.R.m : ℝ)) by linarith) hf0
      linarith
    linarith
  unfold Formalism.MainNotions.WeightDegreeSizes.DegreeCountBound Formalism.MainNotions.WeightDegreeSizes.errG Formalism.MainNotions.WeightDegreeSizes.sumA at *
  change |degPi D u j - (fockDeg D j : ℝ) - topSum L| ≤ _
  rw [abs_le] at hf ⊢
  constructor <;> nlinarith [hf.1, hf.2]
end GlobalTheory.AdmissibleDegree
