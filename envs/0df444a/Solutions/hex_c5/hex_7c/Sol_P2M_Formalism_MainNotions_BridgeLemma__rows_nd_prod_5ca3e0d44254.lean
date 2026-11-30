-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_nd_prod_5ca3e0d44254
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:49:29.726734+00:00
-- url     : https://prove2.me/submissions/9292b1b2-77a1-4d3f-a171-ede61297625e

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Theorems.hex_bd.hex_0e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rDD_nonneg_e898063cccae
import Theorems.hex_0d.hex_86.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_l_nonneg_19d4e69fbf3f
import Theorems.hex_a6.hex_9d.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_P_one_le_2612578d043a
import Theorems.hex_1b.hex_f5.Thm_P2M_Formalism_MainNotions_BridgeLemma__pairCountExponent_nonneg_115451367927
import Theorems.hex_8e.hex_1f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nZ_pos_baa115fbe95b
import Theorems.hex_fe.hex_39.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_nonDegRow
import Theorems.hex_93.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_d_nProduct
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d0.hex_d3.Thm_P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_pos_436500dd4bb1
import Theorems.hex_90.hex_b0.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_cmp_a7ef8b6202f9
import Theorems.hex_14.hex_f9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_NT_pos_c5aaa87d372c
import Theorems.hex_dc.hex_ec.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_XiS_nonneg_ac95e4d503d3
import Theorems.hex_80.hex_ca.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Xi_le_831a9f7d79d1
import Theorems.hex_23.hex_84.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_num_pair_e1a5b5481773
import Theorems.hex_23.hex_dc.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_HHZ_b7a3e2a78e25
import Theorems.hex_3f.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_sizeZ_6d1e12115eed
import Theorems.hex_52.hex_fb.Thm_P2M_Formalism_MainNotions_BridgeLemma__two_le_gg_of_count_hypotheses_42c126c4a580


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (s : ℕ) (hs : 2 ≤ s)
    (hq2 : 4 * (c * D.R.k) + 4 * pairCountExponent D c s + 4 * (c * (D.R.rS : ℝ) ^ 2) + C2 * (D.R.m : ℝ) ^ 2 / 2 +
      12 * ((D.R.rS : ℝ) + 1) ^ 2 ≤ (q : ℝ) / ((D.R.rS : ℝ) + 1))
    (x y : GramM D) (gx : wordPairGramGood X u u' large₂ c x) (gy : wordPairGramGood X u u' large₂ c y) :
    wordSublatticeTripleBound D large₂ u c x y s (rows_DeZ D u u' s x y) *
        (rows_al D large₂ u u' c C2 Ch δ q x * rows_al D large₂ u u' c C2 Ch δ q y) ≤
      rows_R D large₂ u u' c Ch δ s * (sizeZ D large₂.sc.b Ch x ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2)) *
        sizeZ D large₂.sc.b Ch y ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2))) := by
  have hrd := d_rdE_pos h.hH.1
  have hb2 := d_two_le_b D large₂
  have hg2 := two_le_gg_of_count_hypotheses h.hH.1
  have hc := h.hc
  have hv1 : 1 ≤ D.host.v := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, _⟩ := h.hH.1.1
    exact h19
  have hk1 : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hτ0 : 0 ≤ (1 + δ) * rDD D u' := mul_nonneg (by linarith [h.hδ]) (rows_rDD_nonneg D u')
  have hGam0 : 0 < GamS D large₂ := by unfold GamS; exact Real.exp_pos _
  have hx1 := rows_one_le_HHZ D large₂ hc x
  have hy1 := rows_one_le_HHZ D large₂ hc y
  have sx1 := rows_one_le_sizeZ (D := D) large₂.sc.b Ch x
  have sy1 := rows_one_le_sizeZ (D := D) large₂.sc.b Ch y
  have hh0 : 0 ≤ HHZ D large₂.sc.b c x * HHZ D large₂.sc.b c y := mul_nonneg (by linarith) (by linarith)
  have hP1 := rows_P_one_le D large₂ c Ch
  have cx : HHZ D large₂.sc.b c x ≤ rows_P D large₂ c Ch * sizeZ D large₂.sc.b Ch x ^ 4 := rows_HHZ_cmp hrd (by linarith) c Ch x
  have cy : HHZ D large₂.sc.b c y ≤ rows_P D large₂ c Ch * sizeZ D large₂.sc.b Ch y ^ 4 := rows_HHZ_cmp hrd (by linarith) c Ch y
  have hαsq : ∀ Z, wordPairGramGood X u u' large₂ c Z →
      LatticeSumBounds.nTot D.R.k D.R.f D.host.v (wordPairGramProduct D u u' Z) (NT D u) * rows_al D large₂ u u' c C2 Ch δ q Z ^ 2 ≤
        rows_l D large₂ c C2 Ch q Z * ((1 + δ) * rDD D u') := by
    intro Z hZ
    have e : wordPairGramNorm D u u' Z = LatticeSumBounds.nTot D.R.k D.R.f D.host.v (wordPairGramProduct D u u' Z) (NT D u) := d_nProduct h.hH.1 Z
    rw [← e]
    unfold rows_al
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (rows_l_nonneg D large₂ c C2 Ch q hc Z) hτ0) (rows_nZ_pos Y h hZ).le),
      mul_div_cancel₀ _ (rows_nZ_pos Y h hZ).ne']
  have n1 := Formalism.HermitianLatticeCounting.Final.LatticeSumBounds.nonDegRow D.R.k D.R.f s (gg D) D.host.v (NT D u) (wordPairGramProduct D u u' x) (wordPairGramProduct D u u' y)
    (XiS D u (HHZ D large₂.sc.b c x * HHZ D large₂.sc.b c y) c s)
    ((HHZ D large₂.sc.b c x * HHZ D large₂.sc.b c y) ^ pairCountExponent D c s * (c * s * D.R.f) ^ (6 * s * D.R.f))
    (wordSublatticeTripleBound D large₂ u c x y s (rows_DeZ D u u' s x y)) (rows_al D large₂ u u' c C2 Ch δ q x) (rows_al D large₂ u u' c C2 Ch δ q y)
    (rows_l D large₂ c C2 Ch q x) (rows_l D large₂ c C2 Ch q y) ((1 + δ) * rDD D u') hk1 (by omega) (by linarith) (by linarith)
    (rows_NT_pos D u) (gramProductG0_pos Y h.hH.1 h.hT gx) (gramProductG0_pos Y h.hH.1 h.hT gy) (rows_XiS_nonneg D u hh0 hc s)
    (by positivity) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hτ0
    (le_of_eq (by unfold wordSublatticeTripleBound pairCountExponent rows_DeZ; ring)) (hαsq x gx) (hαsq y gy)
  have hXi : XiS D u (HHZ D large₂.sc.b c x * HHZ D large₂.sc.b c y) c s ≤
      XiS D u (rows_P D large₂ c Ch ^ 2) c s * (sizeZ D large₂.sc.b Ch x * sizeZ D large₂.sc.b Ch y) ^ (4 * (c * D.R.k)) := by
    refine rows_Xi_le D u hh0 (by positivity) (one_le_mul_of_one_le_of_one_le sx1 sy1) hc ?_ s
    calc HHZ D large₂.sc.b c x * HHZ D large₂.sc.b c y
        ≤ (rows_P D large₂ c Ch * sizeZ D large₂.sc.b Ch x ^ 4) * (rows_P D large₂ c Ch * sizeZ D large₂.sc.b Ch y ^ 4) :=
          mul_le_mul cx cy (by linarith) (by positivity)
      _ = rows_P D large₂ c Ch ^ 2 * (sizeZ D large₂.sc.b Ch x * sizeZ D large₂.sc.b Ch y) ^ 4 := by ring
  have he : 4 * (c * D.R.k) + 4 * pairCountExponent D c s + 4 * (c * (D.R.rS : ℝ) ^ 2) + C2 * (D.R.m : ℝ) ^ 2 / 2 -
      2 * (q : ℝ) / ((D.R.rS : ℝ) + 1) / 2 ≤ -(12 * ((D.R.rS : ℝ) + 1) ^ 2) := by
    have e : 2 * (q : ℝ) / ((D.R.rS : ℝ) + 1) / 2 = (q : ℝ) / ((D.R.rS : ℝ) + 1) := by ring
    rw [e]; linarith
  have n2 := rows_num_pair (P := rows_P D large₂ c Ch) (σ₁ := sizeZ D large₂.sc.b Ch x) (σ₂ := sizeZ D large₂.sc.b Ch y)
    (h₁ := HHZ D large₂.sc.b c x) (h₂ := HHZ D large₂.sc.b c y)
    (cr := c * (D.R.rS : ℝ) ^ 2) (Γ := GamS D large₂) (a2 := C2 * (D.R.m : ℝ) ^ 2)
    (dq := 2 * (q : ℝ) / ((D.R.rS : ℝ) + 1)) (E1 := pairCountExponent D c s) (F6 := (c * s * D.R.f) ^ (6 * s * D.R.f))
    (XiH := XiS D u (HHZ D large₂.sc.b c x * HHZ D large₂.sc.b c y) c s) (XiP := XiS D u (rows_P D large₂ c Ch ^ 2) c s)
    (ck := c * D.R.k) (e := 12 * ((D.R.rS : ℝ) + 1) ^ 2) (l₁ := rows_l D large₂ c C2 Ch q x) (l₂ := rows_l D large₂ c C2 Ch q y)
    hP1 sx1 sy1 hx1 hy1 cx cy (by positivity) hGam0.le (pairCountExponent_nonneg D hc s) (by positivity)
    (rows_XiS_nonneg D u hh0 hc s) hXi rfl rfl he
  have hA0 : 0 ≤ (2 / gg D) ^ ((s - 1) * D.R.k * D.R.f) *
      ((D.R.k : ℝ) * D.host.v / (Real.exp 1 * Real.pi)) ^ (D.R.k * D.R.f) := by
    have hpi := Real.pi_pos
    have : 0 ≤ gg D := by linarith
    have : 0 ≤ D.host.v := by linarith
    positivity
  calc wordSublatticeTripleBound D large₂ u c x y s (rows_DeZ D u u' s x y) *
        (rows_al D large₂ u u' c C2 Ch δ q x * rows_al D large₂ u u' c C2 Ch δ q y)
      = wordSublatticeTripleBound D large₂ u c x y s (rows_DeZ D u u' s x y) * rows_al D large₂ u u' c C2 Ch δ q x *
          rows_al D large₂ u u' c C2 Ch δ q y := by ring
    _ ≤ _ := n1
    _ = (2 / gg D) ^ ((s - 1) * D.R.k * D.R.f) *
          ((D.R.k : ℝ) * D.host.v / (Real.exp 1 * Real.pi)) ^ (D.R.k * D.R.f) *
          (XiS D u (HHZ D large₂.sc.b c x * HHZ D large₂.sc.b c y) c s *
            ((HHZ D large₂.sc.b c x * HHZ D large₂.sc.b c y) ^ pairCountExponent D c s * (c * s * D.R.f) ^ (6 * s * D.R.f)) *
            Real.sqrt (rows_l D large₂ c C2 Ch q x * rows_l D large₂ c C2 Ch q y)) * ((1 + δ) * rDD D u') := by ring
    _ ≤ (2 / gg D) ^ ((s - 1) * D.R.k * D.R.f) *
          ((D.R.k : ℝ) * D.host.v / (Real.exp 1 * Real.pi)) ^ (D.R.k * D.R.f) *
          (XiS D u (rows_P D large₂ c Ch ^ 2) c s * ((rows_P D large₂ c Ch ^ pairCountExponent D c s) ^ 2 *
            (rows_P D large₂ c Ch ^ (c * (D.R.rS : ℝ) ^ 2)) ^ 2 * (c * s * D.R.f) ^ (6 * s * D.R.f) * GamS D large₂) *
            (sizeZ D large₂.sc.b Ch x ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2)) *
              sizeZ D large₂.sc.b Ch y ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2)))) * ((1 + δ) * rDD D u') :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n2 hA0) hτ0
    _ = _ := by unfold rows_R; ring
end Formalism.MainNotions.BridgeLemma₂
