-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.matRel_smono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:47:00.093342+00:00
-- url     : https://prove2.me/submissions/6fb4d6f7-8af9-4717-a7a6-1a7945748e1c

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_5f.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellInv
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma
namespace Formalism.L2.SG.Pf.FinXP
section Mono
variable {K : Type} [Field K] [StarRing K] {n : ℕ}
private theorem matRel_smono_lemma (π : Fin n → Fin n) (hπ : ∀ a, π (π a) = a) (c ε : Fin n → K)
    (A A' : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    (Aᴴ * smono π c ε + smono π c ε * A') a b =
      star (A (π b) a) * (c (π b) * ε b) + c a * ε (π a) * A' (π a) b := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smono]
  congr 1
  · rw [Finset.sum_eq_single (π b)]
    · rw [if_pos (hπ b).symm]
    · intro k _ hk
      rw [if_neg (fun h => hk (by rw [h, hπ])), zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single (π a)]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg hk, zero_mul, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
end Mono
section PtStruct
variable {K : Type} [Field K]
end PtStruct
section Cell
variable {K : Type} [Field K] [StarRing K] {r : ℕ}
end Cell
section Geo
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
end Geo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf.FinXP
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
variable {K : Type} [Field K] [StarRing K] {n : ℕ}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution (π : Fin n → Fin n) (hπ : ∀ a, π (π a) = a) (c ε : Fin n → K) (hc : ∀ a, c a ≠ 0)
    (hε : ∀ a, ε a ≠ 0) (hεs : ∀ (y : Fin n) (h : y.val + 1 < n), ε ⟨y.val + 1, h⟩ = -ε y)
    (hP : ∀ (y : Fin n) (h : y.val + 1 < n),
      ((π ⟨y.val + 1, h⟩).val + 1 = (π y).val ∧ c ⟨y.val + 1, h⟩ = c y) ∨ (π y).val < (π ⟨y.val + 1, h⟩).val) :
    MatRel (smono π c ε) := by
  intro A A' hA hA' hR
  have hE : ∀ a b, star (A (π b) a) * (c (π b) * ε b) + c a * ε (π a) * A' (π a) b = 0 := by
    intro a b
    rw [← matRel_smono_lemma π hπ c ε A A' a b, hR]
    rfl

  have hF1 : ∀ (y : Fin n) (h : y.val + 1 < n), ¬ ((π ⟨y.val + 1, h⟩).val + 1 = (π y).val) →
      A y ⟨y.val + 1, h⟩ = 0 ∧ A' y ⟨y.val + 1, h⟩ = 0 := by
    intro y h hn
    have hlt : (π y).val < (π ⟨y.val + 1, h⟩).val := by
      rcases hP y h with h1 | h1
      · exact absurd h1.1 hn
      · exact h1
    constructor
    · have e := hE ⟨y.val + 1, h⟩ (π y)
      rw [hπ, hA' _ _ (Fin.le_def.mpr hlt.le), mul_zero, add_zero] at e
      exact star_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (mul_ne_zero (hc y) (hε (π y))))
    · have e := hE (π y) ⟨y.val + 1, h⟩
      rw [hπ, hA _ _ (Fin.le_def.mpr hlt.le), star_zero, zero_mul, zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (hc _) (hε _))

  have hF2 : ∀ (y : Fin n) (h : y.val + 1 < n) (hs : (π ⟨y.val + 1, h⟩).val + 1 = (π y).val),
      A y ⟨y.val + 1, h⟩ = star (A' (π ⟨y.val + 1, h⟩)
        ⟨(π ⟨y.val + 1, h⟩).val + 1, by have := (π y).isLt; omega⟩) := by
    intro y h hs
    have hcc : c ⟨y.val + 1, h⟩ = c y := by
      rcases hP y h with h1 | h1
      · exact h1.2
      · exact absurd h1 (by omega)
    have hzs : (⟨(π ⟨y.val + 1, h⟩).val + 1, by have := (π y).isLt; omega⟩ : Fin n) = π y :=
      Fin.ext hs
    have hεz := hεs (π ⟨y.val + 1, h⟩) (by have := (π y).isLt; omega)
    rw [hzs] at hεz ⊢
    have e := hE ⟨y.val + 1, h⟩ (π y)
    rw [hπ, hcc, hεz] at e
    have e2 : c y * ε (π ⟨y.val + 1, h⟩) *
        (A' (π ⟨y.val + 1, h⟩) (π y) - star (A y ⟨y.val + 1, h⟩)) = 0 := by
      linear_combination e
    have h3 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero (hc y) (hε _))
    rw [sub_eq_zero.mp h3, star_star]
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : Fin n → Fin n, ∀ y, ψ y = if h : y.val + 1 < n then
      (if (π ⟨y.val + 1, h⟩).val + 1 = (π y).val then π ⟨y.val + 1, h⟩ else y) else y :=
    ⟨_, fun _ => rfl⟩
  have hψ : Function.Involutive ψ := by
    intro y
    by_cases h : y.val + 1 < n
    · by_cases hs : (π ⟨y.val + 1, h⟩).val + 1 = (π y).val
      · have hy : ψ y = π ⟨y.val + 1, h⟩ := by rw [hψdef, dif_pos h, if_pos hs]
        have h' : (π ⟨y.val + 1, h⟩).val + 1 < n := by have := (π y).isLt; omega
        have hzs : (⟨(π ⟨y.val + 1, h⟩).val + 1, h'⟩ : Fin n) = π y := Fin.ext hs
        have hs' : (π ⟨(π ⟨y.val + 1, h⟩).val + 1, h'⟩).val + 1 = (π (π ⟨y.val + 1, h⟩)).val := by
          rw [hzs, hπ, hπ]
        rw [hy, hψdef (π ⟨y.val + 1, h⟩), dif_pos h', if_pos hs', hzs, hπ]
      · have hy : ψ y = y := by rw [hψdef, dif_pos h, if_neg hs]
        rw [hy, hy]
    · have hy : ψ y = y := by rw [hψdef, dif_neg h]
      rw [hy, hy]
  have hg : ∀ y : Fin n, (if h : y.val + 1 < n then A y ⟨y.val + 1, h⟩ else 0) =
      star (if h : (ψ y).val + 1 < n then A' (ψ y) ⟨(ψ y).val + 1, h⟩ else 0) := by
    intro y
    by_cases h : y.val + 1 < n
    · by_cases hs : (π ⟨y.val + 1, h⟩).val + 1 = (π y).val
      · have hy : ψ y = π ⟨y.val + 1, h⟩ := by rw [hψdef, dif_pos h, if_pos hs]
        have h' : (π ⟨y.val + 1, h⟩).val + 1 < n := by have := (π y).isLt; omega
        rw [hy, dif_pos h, dif_pos h']
        exact hF2 y h hs
      · have hy : ψ y = y := by rw [hψdef, dif_pos h, if_neg hs]
        rw [hy, dif_pos h, dif_pos h, (hF1 y h hs).1, (hF1 y h hs).2, star_zero]
    · have hy : ψ y = y := by rw [hψdef, dif_neg h]
      rw [hy, dif_neg h, dif_neg h, star_zero]
  unfold supSum
  rw [Finset.sum_congr rfl (fun y _ => hg y), star_sum]
  exact Equiv.sum_comp (Function.Involutive.toPerm ψ hψ)
    (fun y => star (if h : y.val + 1 < n then A' y ⟨y.val + 1, h⟩ else 0))
end Formalism.L2.SG.Pf.FinXP
