-- Prove2me | solution 1 for Formalism.L2.Col.residueR1_lifts_to_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:36:11.763385+00:00
-- url     : https://prove2.me/submissions/e14cdc3f-66db-48d6-a4f0-3ba131a07995

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_ba.hex_ba.Thm_Formalism_L2_Col_residue_basisVec_eq_single
import Theorems.hex_ce.hex_3c.Thm_Formalism_L2_Col_ob2rMat_mul
import Theorems.hex_7c.hex_bc.Thm_Formalism_L2_Col_ob2rMat_one
import Theorems.hex_39.hex_7b.Thm_Formalism_L2_Col_blockTriangular_mulVec_mem_partialFlag
import Theorems.hex_d6.hex_3a.Thm_Formalism_L2_Col_residueR1_matrix_blockTriangular
import Theorems.hex_b0.hex_a0.Thm_Formalism_L2_Col_mulVec_mem_scaledLattice
import Theorems.hex_14.hex_45.Thm_Formalism_L2_Col_mulVec_single_apply_alt
import Theorems.hex_ad.hex_9c.Thm_Formalism_L2_Col_ob2rConj_ent
import Theorems.hex_e4.hex_20.Thm_Formalism_L2_Col_ob2rConj_mul
import Theorems.hex_6d.hex_d4.Thm_Formalism_L2_Col_ob2rConj_one
import Theorems.hex_68.hex_ca.Thm_Formalism_L2_Col_ob2rConj_zero
import Theorems.hex_3a.hex_89.Thm_Formalism_L2_Col_mulVec_basisVec_of_identity_column
import Theorems.hex_76.hex_af.Thm_Formalism_L2_Col_conjugate_identity_column
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_94.hex_26.Thm_Formalism_L2_Col_basisVec_eq_single
import Theorems.hex_43.hex_1f.Thm_Formalism_L2_Col_ciEquiv_apply
import Theorems.hex_f2.hex_eb.Thm_Formalism_L2_Col_ciEquiv_inv_apply
import Theorems.hex_95.hex_5e.Thm_Formalism_L2_Col_ciLiftM_apply
import Theorems.hex_af.hex_ac.Thm_Formalism_L2_Col_ciLiftM_blockTriangular
import Theorems.hex_ab.hex_2f.Thm_Formalism_L2_Col_ciLiftM_det_ne
import Theorems.hex_7a.hex_27.Thm_Formalism_L2_Col_ciLiftM_int
import Theorems.hex_5a.hex_b5.Thm_Formalism_L2_Col_ciLiftM_inv_int
import Theorems.hex_5e.hex_e9.Thm_Formalism_L2_Col_ciLiftM_red
import Theorems.hex_17.hex_18.Thm_Formalism_L2_Col_ciLift_one
import Theorems.hex_27.hex_5b.Thm_Formalism_L2_Col_ciLift_zero
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq0 : (q : E) ≠ 0) {n c : ℕ}
    (ρ : (Fin (n + c) → 𝓞 E ⧸ P.asIdeal) ≃ₗ[𝓞 E ⧸ P.asIdeal] (Fin (n + c) → 𝓞 E ⧸ P.asIdeal))
    (hρ : ρ ∈ Loc.R1 (𝓞 E ⧸ P.asIdeal) n c) :
    ∃ ρ' ∈ Loc.R1 E n c, ρ' ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1) ∧ ob2M P q ρ' = ob2rMat ρ := by
  have hRR : ob2rMat ρ * ob2rMat ρ⁻¹ = 1 := by rw [← ob2rMat_mul, mul_inv_cancel, ob2rMat_one]
  have hRR' : ob2rMat ρ⁻¹ * ob2rMat ρ = 1 := by rw [← ob2rMat_mul, inv_mul_cancel, ob2rMat_one]
  let U : GL (Fin (n + c)) (𝓞 E ⧸ P.asIdeal) := ⟨ob2rMat ρ, ob2rMat ρ⁻¹, hRR, hRR'⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ciLiftM P (ob2rMat ρ) := ⟨_, rfl⟩
  have hL0 : ∀ l s, ob2rMat ρ l s = 0 → L l s = 0 := fun l s h => by rw [hL, ciLiftM_apply, h, ciLift_zero, map_zero]
  have hL1 : ∀ l s, ob2rMat ρ l s = 1 → L l s = 1 := fun l s h => by rw [hL, ciLiftM_apply, h, ciLift_one, map_one]
  have hdet : IsUnit L.det := isUnit_iff_ne_zero.2 (by rw [hL]; exact ciLiftM_det_ne U)
  have hLi : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hdet
  have hLi' : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hdet
  have hG1 : ob2rConj q n c L * ob2rConj q n c L⁻¹ = 1 := by rw [ob2rConj_mul hq0, hLi, ob2rConj_one hq0]
  have hG2 : ob2rConj q n c L⁻¹ * ob2rConj q n c L = 1 := by rw [ob2rConj_mul hq0, hLi', ob2rConj_one hq0]
  have hLint : ∀ l s, IntAt P (L l s) := by rw [hL]; exact ciLiftM_int _
  have hLiint : ∀ l s, IntAt P (L⁻¹ l s) := by rw [hL]; exact ciLiftM_inv_int U
  have hLred : ∀ l s, redP P (L l s) = ob2rMat ρ l s := by rw [hL]; exact ciLiftM_red _
  have hBR : (ob2rMat ρ).BlockTriangular (ob2rGam n) := residueR1_matrix_blockTriangular hρ.1
  have hBL : L.BlockTriangular (ob2rGam n) := by rw [hL]; exact ciLiftM_blockTriangular hBR
  have : Invertible L := Matrix.invertibleOfIsUnitDet L hdet
  have hBLi : L⁻¹.BlockTriangular (ob2rGam n) := Matrix.blockTriangular_inv_of_blockTriangular hBL
  have hBG : (ob2rConj q n c L).BlockTriangular (ob2rGam n) := fun l s h => ob2rConj_zero (hBL h)
  have hBGi : (ob2rConj q n c L⁻¹).BlockTriangular (ob2rGam n) := fun l s h => ob2rConj_zero (hBLi h)
  obtain ⟨ρ', hap, hapi⟩ : ∃ ρ' : Sp E (n + c) ≃ₗ[E] Sp E (n + c),
      (∀ v, ρ' v = (ob2rConj q n c L).mulVec v) ∧ ∀ v, ρ'⁻¹ v = (ob2rConj q n c L⁻¹).mulVec v :=
    ⟨ciEquiv _ _ hG1 hG2, ciEquiv_apply _ _ hG1 hG2, ciEquiv_inv_apply _ _ hG1 hG2⟩

  have hcolR : ∀ i (l : Fin (n + c)) (hi : n + i < n + c), n + i ≤ l.1 →
      ob2rMat ρ l ⟨n + i, hi⟩ = if l.1 = (⟨n + i, hi⟩ : Fin (n + c)).1 then 1 else 0 := by
    intro i l hi hl
    have h := hρ.1.2.2 i
    rw [residue_basisVec_eq_single hi] at h
    have h3 := h l (show ¬ l.1 < n + i by omega)
    rw [Pi.sub_apply, Pi.single_apply] at h3
    show ρ (Pi.single ⟨n + i, hi⟩ 1) l = _
    by_cases he : l.1 = n + i
    · rw [if_pos (Fin.ext he), sub_eq_zero] at h3
      rw [if_pos he]
      exact h3
    · rw [if_neg (fun h' => he (by rw [h'])), sub_zero] at h3
      rw [if_neg he]
      exact h3
  have hcol0 : ∀ (l : Fin (n + c)) (hi : n < n + c), ob2rMat ρ l ⟨n, hi⟩ = if l.1 = (⟨n, hi⟩ : Fin (n + c)).1 then 1 else 0 := by
    intro l hi
    have h := congrFun hρ.1.2.1 l
    rw [residue_basisVec_eq_single hi, Pi.single_apply] at h
    show ρ (Pi.single ⟨n, hi⟩ 1) l = _
    rw [h]
    by_cases he : l.1 = n
    · rw [if_pos (Fin.ext he), if_pos he]
    · rw [if_neg (fun h' => he (by rw [h'])), if_neg he]
  have hfix0 : ρ' (Loc.eN E (n + c) n) = Loc.eN E (n + c) n := by
    rw [hap]
    exact mulVec_basisVec_of_identity_column _ fun l hi => conjugate_identity_column hq0 hL0 hL1 (hcol0 l hi)
  have hUfl : ∀ i, ∀ v ∈ Loc.Ufl E n c i, ρ' v ∈ Loc.Ufl E n c i := fun i v hv => by
    rw [hap]
    exact blockTriangular_mulVec_mem_partialFlag _ hBG hv
  have hUfli : ∀ i, ∀ v ∈ Loc.Ufl E n c i, ρ'⁻¹ v ∈ Loc.Ufl E n c i := fun i v hv => by
    rw [hapi]
    exact blockTriangular_mulVec_mem_partialFlag _ hBGi hv
  have haux : ∀ i, ρ' (Loc.eN E (n + c) (n + i)) - Loc.eN E (n + c) (n + i) ∈ Loc.Ufl E n c i := by
    intro i
    by_cases hi : n + i < n + c
    · rw [basisVec_eq_single hi, hap]
      intro l hl
      have hl' : ¬ l.1 < n + i := hl
      rw [Pi.sub_apply, mulVec_single_apply_alt, conjugate_identity_column hq0 hL0 hL1 (hcolR i l hi (by omega)), Pi.single_apply]
      by_cases he : l.1 = n + i
      · rw [if_pos he, if_pos (Fin.ext he), sub_self]
      · rw [if_neg he, if_neg (fun h' => he (by rw [h'])), sub_zero]
    · have h0 : Loc.eN E (n + c) (n + i) = 0 := by
        funext l
        unfold Loc.eN
        rw [if_neg (by have := l.2; omega)]
        rfl
      rw [h0, map_zero, sub_zero]
      exact zero_mem _
  have hR1 : Loc.R1cond E n c ρ' := ⟨hUfl, hfix0, haux⟩
  have hR1i : Loc.R1cond E n c ρ'⁻¹ := by
    refine ⟨hUfli, ?_, fun i => ?_⟩
    · conv_lhs => rw [← hfix0]
      exact ρ'.symm_apply_apply _
    · have e1 : ρ'⁻¹ (Loc.eN E (n + c) (n + i)) - Loc.eN E (n + c) (n + i) =
          -(ρ'⁻¹ (ρ' (Loc.eN E (n + c) (n + i)) - Loc.eN E (n + c) (n + i))) := by
        rw [map_sub, show ρ'⁻¹ (ρ' (Loc.eN E (n + c) (n + i))) = Loc.eN E (n + c) (n + i) from ρ'.symm_apply_apply _]
        abel
      rw [e1]
      exact neg_mem (hUfli i _ (haux i))
  have hmapG : ∀ v ∈ LocE.lamY P q n c (fun i => i + 1), (ob2rConj q n c L).mulVec v ∈ LocE.lamY P q n c (fun i => i + 1) :=
    fun v hv => mulVec_mem_scaledLattice hq0 _ _ (fun l l' => by rw [ob2rConj_ent hq0]; exact hLint l l') hv
  have hmapGi : ∀ v ∈ LocE.lamY P q n c (fun i => i + 1), (ob2rConj q n c L⁻¹).mulVec v ∈ LocE.lamY P q n c (fun i => i + 1) :=
    fun v hv => mulVec_mem_scaledLattice hq0 _ _ (fun l l' => by rw [ob2rConj_ent hq0]; exact hLiint l l') hv
  refine ⟨ρ', ⟨hR1, hR1i⟩, fun x => ⟨fun hx => ?_, fun hx => by rw [hap]; exact hmapG x hx⟩, ?_⟩
  · have h2 := hmapGi _ hx
    rwa [← hapi, show ρ'⁻¹ (ρ' x) = x from ρ'.symm_apply_apply x] at h2
  · ext l s
    unfold ob2M
    rw [hap, mulVec_single_apply_alt, ob2rConj_ent hq0, hLred]
end Formalism.L2.Col
