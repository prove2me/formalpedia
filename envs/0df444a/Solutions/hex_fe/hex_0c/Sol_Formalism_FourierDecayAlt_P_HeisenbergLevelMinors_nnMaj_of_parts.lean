-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.HeisenbergLevelMinors.nnMaj_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:18:28.837214+00:00
-- url     : https://prove2.me/submissions/50cfc7d1-ae6c-4e5a-b9e4-0bf285ad60bc

import Definitions.hex_90.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JDomBoundOfNnMaj
import Definitions.hex_28.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfJqSmoothOfNnMaj
import Definitions.hex_20.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LastLevelSliceOfScalar
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_49.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormBallVolumes
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_f7.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLevelMinors
import Theorems.hex_8f.hex_1e.Thm_Formalism_FourierDecayAlt_P_HeisenbergLevelMinors_list_prod_le
import Theorems.hex_86.hex_65.Thm_Formalism_FourierDecayAlt_P_HeisenbergLevelMinors_gN_inv_le
import Theorems.hex_0e.hex_66.Thm_Formalism_FourierDecayAlt_P_HeisenbergLevelMinors_uw_bound
import Theorems.hex_d9.hex_09.Thm_Formalism_FourierDecayAlt_P_HeisenbergLevelMinors_intN
import Theorems.hex_5b.hex_46.Thm_Formalism_FourierDecayAlt_P_HeisenbergLevelMinors_letter_bound
import Theorems.hex_22.hex_f5.Thm_Formalism_FourierDecayAlt_P_HeisenbergLevelMinors_neg_rpow_bound
import Theorems.hex_e5.hex_4e.Thm_Formalism_FourierDecayAlt_P_HeisenbergLevelMinors_split_bound
import Theorems.hex_36.hex_d9.Thm_Formalism_FourierDecayAlt_P_B2x3_compactW
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_67.hex_8c.Thm_Formalism_FourierDecayAlt_P_B5_ae_inSS
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_70.hex_2a.Thm_Formalism_FourierDecayAlt_P_B6_ae_inSS
import Theorems.hex_b1.hex_9f.Thm_Formalism_FourierDecayAlt_P_B6_gN_mul_le
import Theorems.hex_d8.hex_ca.Thm_Formalism_FourierDecayAlt_P_B6_gN_nonneg
import Theorems.hex_a6.hex_85.Thm_Formalism_FourierDecayAlt_P_B6_gN_pos
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_8e.hex_5c.Thm_Formalism_FourierDecayAlt_P_B7_ae_inSS
import Theorems.hex_1c.hex_52.Thm_Formalism_FourierDecayAlt_P_B7_sgs_mem
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_11.hex_83.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_pos
import Theorems.hex_8c.hex_75.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_finite
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HeisenbergLevelMinors
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.HeisenbergLevelMinors
theorem _root_.solution : NNMinor → NNVol → Formalism.FourierDecayAlt.P.JFxDs2.NNMaj := by
  intro hM hV k r Wp Wq _ _ _ _ D A m hThr K hK hKO
  have hnn1 : (1 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r + k + 1)
  have hT := hThr
  unfold TransportedAlt at hT
  rw [lt_div_iff₀ (by positivity)] at hT
  have hrm : 0 ≤ 6 * (r : ℝ) * (m : ℝ) := by positivity
  have hA2pos : 0 < A - 6 * (r : ℝ) * (m : ℝ) := by nlinarith
  have hApos : 0 < A := by linarith
  have he0 : (0 : ℝ) < ((3 * (r + 1) : ℕ) : ℝ) := by positivity
  set β : ℝ := (A - 6 * (r : ℝ) * (m : ℝ)) / (2 * ((3 * (r + 1) : ℕ) : ℝ)) with hβ
  have hcast : ((3 * (r + 1) : ℕ) : ℝ) = 3 * ((r : ℝ) + 1) := by push_cast; ring
  have hβn : ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 < β := by
    rw [hβ, lt_div_iff₀ (by positivity), hcast]
    have : 0 ≤ ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 * ((r : ℝ) + 1) := by positivity
    nlinarith
  have hβ0 : 0 ≤ β := le_trans (sq_nonneg _) hβn.le
  have h2eβ : 2 * ((3 * (r + 1) : ℕ) : ℝ) * β = A - 6 * (r : ℝ) * (m : ℝ) := by
    rw [hβ]; field_simp
  obtain ⟨CW1, hCW1, hW1⟩ := uw_bound D.z_mem D.T_pos
  obtain ⟨CW2, hCW2, hW2⟩ := uw_bound D.z'_mem D.T'_pos
  set CW : ℝ := max CW1 CW2 with hCWd
  have hCW : 1 ≤ CW := le_trans hCW1 (le_max_left _ _)
  set CH : ℝ := gN (Hpk k r) ^ 2 with hCHd
  have hCH : 0 ≤ CH := sq_nonneg _
  set CI : ℝ := max (CH * CW) 1 with hCId
  have hCI : 1 ≤ CI := le_max_right _ _
  set CN : ℝ := max CH 1 with hCNd
  have hCN : 1 ≤ CN := le_max_right _ _
  obtain ⟨Cm, hCm⟩ := hM k r D.z D.z' K hK (fun g hg => ⟨(hKO hg).1, (hKO hg).2.1⟩)
  set Cm' : ℝ := max Cm 1 with hCmd
  have hCm' : 1 ≤ Cm' := le_max_right _ _
  set a : ℝ := max (CI * CN * CW * ((2 * r + k + 1 : ℕ) : ℝ) * Cm' ^ 2) 1 with had
  have ha : 1 ≤ a := le_max_right _ _
  set c : ℝ := CW * CI with hcd
  have hc : 1 ≤ c := by nlinarith
  set K0 : ℝ := a ^ m * c ^ A * (Cm' ^ β * Cm' ^ β) with hK0
  have haa : CI * CN * CW * ((2 * r + k + 1 : ℕ) : ℝ) * Cm' ^ 2 ≤ a := le_max_left _ _
  have hCmle : Cm ≤ Cm' := le_max_left _ _
  have hCNle : CH ≤ CN := le_max_left _ _
  have hCIle : CH * CW ≤ CI := le_max_left _ _
  have hCW1le : CW1 ≤ CW := le_max_left _ _
  have hCW2le : CW2 ≤ CW := le_max_right _ _
  clear_value K0 c a Cm' CN CI CH CW

  have hWb : ∀ h, h ∈ UWset k r D.z ∨ h ∈ UWset k r D.z' → gN h ≤ CW ∧ gN h⁻¹ ≤ CI := by
    intro h hh
    have hG : h ∈ GV k r := by rcases hh with hh | hh <;> exact hh.1
    have h1 : gN h ≤ CW := by
      rcases hh with hh | hh
      · exact le_trans (hW1 h hh) hCW1le
      · exact le_trans (hW2 h hh) hCW2le
    refine ⟨h1, le_trans (gN_inv_le hG) (le_trans ?_ hCIle)⟩
    rw [← hCHd]; exact mul_le_mul_of_nonneg_left h1 hCH
  refine ⟨fun p => K0 * (gN (Matrix.of p.1.2 : Mat k r) ^ (-β) * gN (Matrix.of p.2.2 : Mat k r) ^ (-β)), ?_, ?_⟩
  · have hfW : IsFiniteMeasure D.μW := RankOneEmbeddings.R1.haar_finite B2x3.compactW D.z_mem D.T_pos D.haarW
    have hfW' : IsFiniteMeasure D.μW' := RankOneEmbeddings.R1.haar_finite B2x3.compactW D.z'_mem D.T'_pos D.haarW'
    have hsN := B5.haar_sigmaFinite D.haarN
    have hN := intN hV D.haarN hβn
    have i1 : Integrable (fun q : Mt k r × Mt k r => (1 : ℝ) * gN (Matrix.of q.2 : Mat k r) ^ (-β))
        (D.μW.prod D.μN) := (integrable_const (1 : ℝ)).mul_prod hN
    have i2 : Integrable (fun q : Mt k r × Mt k r => (1 : ℝ) * gN (Matrix.of q.2 : Mat k r) ^ (-β))
        (D.μW'.prod D.μN) := (integrable_const (1 : ℝ)).mul_prod hN
    have i3 := (i1.mul_prod i2).const_mul K0
    unfold RealPlaceData.μSS
    refine i3.congr (Eventually.of_forall fun p => ?_)
    simp only [one_mul]
  · intro u v hu hv hl g hg
    filter_upwards [B5.ae_inSS D] with p hp
    have hgG : g ∈ GV k r := (hKO hg).1
    obtain ⟨hh, hn, hh', hn'⟩ := hp
    have hnG : (Matrix.of p.1.2 : Mat k r) ∈ GV k r := hn.1
    have hn'G : (Matrix.of p.2.2 : Mat k r) ∈ GV k r := hn'.1
    have hxG : (Matrix.of p.1.2 : Mat k r)⁻¹ * g * Matrix.of p.2.2 ∈ GV k r :=
      WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul (WeylGroupFacts.uh_inv hnG) hgG) hn'G
    set x : Mat k r := (Matrix.of p.1.2 : Mat k r)⁻¹ * g * Matrix.of p.2.2 with hxd
    have hx1 : 1 ≤ gN x := BetaSesquilinearity.gN_ge_one hxG
    have hx0 : 0 < gN x := by linarith
    obtain ⟨hm1, hm2⟩ := hCm g hg _ hn _ hn'
    have hxp : 0 ≤ gN x ^ (3 * r) := pow_nonneg (B6.gN_nonneg _) _
    have hn1 : gN (Matrix.of p.1.2 : Mat k r) ≤ Cm' * gN x ^ (3 * r) :=
      le_trans hm1 (mul_le_mul_of_nonneg_right hCmle hxp)
    have hn2 : gN (Matrix.of p.2.2 : Mat k r) ≤ Cm' * gN x ^ (3 * r) :=
      le_trans hm2 (mul_le_mul_of_nonneg_right hCmle hxp)

    have hsq : ∀ y : Mat k r, 0 ≤ gN y → gN y ≤ Cm' * gN x ^ (3 * r) →
        CI * CN * CW * ((2 * r + k + 1 : ℕ) : ℝ) * gN y ^ 2 ≤ a * gN x ^ (6 * r) := by
      intro y hy0 hy
      have h1 : gN y ^ 2 ≤ Cm' ^ 2 * gN x ^ (6 * r) := by
        calc gN y ^ 2 ≤ (Cm' * gN x ^ (3 * r)) ^ 2 := pow_le_pow_left₀ hy0 hy 2
          _ = Cm' ^ 2 * gN x ^ (6 * r) := by rw [mul_pow, ← pow_mul]; ring_nf
      have h0 : 0 ≤ CI * CN * CW * ((2 * r + k + 1 : ℕ) : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (Nat.cast_nonneg _)
      calc CI * CN * CW * ((2 * r + k + 1 : ℕ) : ℝ) * gN y ^ 2
          ≤ CI * CN * CW * ((2 * r + k + 1 : ℕ) : ℝ) * (Cm' ^ 2 * gN x ^ (6 * r)) :=
            mul_le_mul_of_nonneg_left h1 h0
        _ = (CI * CN * CW * ((2 * r + k + 1 : ℕ) : ℝ) * Cm' ^ 2) * gN x ^ (6 * r) := by ring
        _ ≤ a * gN x ^ (6 * r) :=
            mul_le_mul_of_nonneg_right haa (pow_nonneg (B6.gN_nonneg _) _)
    have hnInv : ∀ y : Mat k r, y ∈ GV k r → gN y⁻¹ ≤ CN * gN y := fun y hy =>
      le_trans (gN_inv_le hy) (by rw [← hCHd]; exact mul_le_mul_of_nonneg_right hCNle (B6.gN_nonneg _))
    set L : ℝ := a * gN x ^ (6 * r) with hLd
    have hL1 : 1 ≤ L := by
      have : 1 ≤ gN x ^ (6 * r) := one_le_pow₀ hx1
      nlinarith
    have hU : ∀ X ∈ u, 0 ≤ ‖AdL p X‖ ∧ ‖AdL p X‖ ≤ L := by
      intro X hX
      refine ⟨norm_nonneg _, le_trans ?_ (hsq _ (B6.gN_nonneg _) hn1)⟩
      exact letter_bound (by linarith) (by linarith) (hu X hX) (hWb _ (Or.inl hh)).2 (hWb _ (Or.inl hh)).1
        (hnInv _ hnG)
    have hV' : ∀ X ∈ v, 0 ≤ ‖AdR p X‖ ∧ ‖AdR p X‖ ≤ L := by
      intro X hX
      refine ⟨norm_nonneg _, le_trans ?_ (hsq _ (B6.gN_nonneg _) hn2)⟩
      exact letter_bound (by linarith) (by linarith) (hv X hX) (hWb _ (Or.inr hh')).2 (hWb _ (Or.inr hh')).1
        (hnInv _ hn'G)
    obtain ⟨pu0, pu⟩ := list_prod_le (u.map fun X => ‖AdL p X‖) L (by
      intro y hy; obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hy; exact hU X hX)
    obtain ⟨pv0, pv⟩ := list_prod_le (v.map fun X => ‖AdR p X‖) L (by
      intro y hy; obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hy; exact hV' X hX)
    rw [List.length_map] at pu pv
    have hUV : (u.map fun X => ‖AdL p X‖).prod * (v.map fun X => ‖AdR p X‖).prod ≤ a ^ m * gN x ^ (6 * r * m) := by
      calc _ ≤ L ^ u.length * L ^ v.length := mul_le_mul pu pv pv0 (pow_nonneg (by linarith) _)
        _ = L ^ (u.length + v.length) := (pow_add _ _ _).symm
        _ ≤ L ^ m := pow_le_pow_right₀ hL1 hl
        _ = a ^ m * gN x ^ (6 * r * m) := by rw [hLd, mul_pow, ← pow_mul]

    have hsG : sgs p g ∈ GV k r := B7.sgs_mem D ⟨hh, hn, hh', hn'⟩ hgG
    have hs0 : 0 < gN (sgs p g) := B6.gN_pos hsG
    have hhu := WeylGroupFacts.isUnit_of_uh hh.1
    have hh'u := WeylGroupFacts.isUnit_of_uh hh'.1
    have hxe : x = Matrix.of p.1.1 * sgs p g * (Matrix.of p.2.1 : Mat k r)⁻¹ := by
      rw [hxd]; unfold sgs
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ hhu, Matrix.mul_nonsing_inv _ hh'u, Matrix.mul_one]
    have hxs : gN x ≤ c * gN (sgs p g) := by
      rw [hxe]
      calc gN (Matrix.of p.1.1 * sgs p g * (Matrix.of p.2.1 : Mat k r)⁻¹)
          ≤ gN (Matrix.of p.1.1 * sgs p g) * gN (Matrix.of p.2.1 : Mat k r)⁻¹ := B6.gN_mul_le _ _
        _ ≤ (gN (Matrix.of p.1.1 : Mat k r) * gN (sgs p g)) * gN (Matrix.of p.2.1 : Mat k r)⁻¹ :=
            mul_le_mul_of_nonneg_right (B6.gN_mul_le _ _) (B6.gN_nonneg _)
        _ ≤ (CW * gN (sgs p g)) * CI :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hWb _ (Or.inl hh)).1 (B6.gN_nonneg _))
              (hWb _ (Or.inr hh')).2 (B6.gN_nonneg _) (mul_nonneg (by linarith) (B6.gN_nonneg _))
        _ = c * gN (sgs p g) := by rw [hcd]; ring
    have hS := neg_rpow_bound hx0 hs0 (by linarith) hApos hxs

    have hsplit := split_bound (3 * (r + 1)) hx1 (B6.gN_pos hnG) (B6.gN_pos hn'G) (by linarith : (0 : ℝ) < Cm') hβ0
      (le_trans hn1 (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (show 3 * r ≤ 3 * (r + 1) by omega))
        (by linarith : (0 : ℝ) ≤ Cm')))
      (le_trans hn2 (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (show 3 * r ≤ 3 * (r + 1) by omega))
        (by linarith : (0 : ℝ) ≤ Cm')))
    rw [h2eβ] at hsplit
    have hcomb : gN x ^ (6 * r * m) * gN x ^ (-A) = gN x ^ (-(A - 6 * (r : ℝ) * (m : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; congr 1; push_cast; ring
    have ham : 0 ≤ a ^ m * gN x ^ (6 * r * m) := mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (B6.gN_nonneg _) _)
    calc (u.map fun X => ‖AdL p X‖).prod * (v.map fun X => ‖AdR p X‖).prod * gN (sgs p g) ^ (-A)
        ≤ (a ^ m * gN x ^ (6 * r * m)) * (c ^ A * gN x ^ (-A)) :=
          mul_le_mul hUV hS (Real.rpow_nonneg hs0.le _) ham
      _ = a ^ m * c ^ A * (gN x ^ (6 * r * m) * gN x ^ (-A)) := by ring
      _ = a ^ m * c ^ A * gN x ^ (-(A - 6 * (r : ℝ) * (m : ℝ))) := by rw [hcomb]
      _ ≤ a ^ m * c ^ A * (Cm' ^ β * Cm' ^ β * (gN (Matrix.of p.1.2 : Mat k r) ^ (-β) *
            gN (Matrix.of p.2.2 : Mat k r) ^ (-β))) :=
          mul_le_mul_of_nonneg_left hsplit (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
      _ = _ := by rw [hK0]; ring
end Formalism.FourierDecayAlt.P.HeisenbergLevelMinors
