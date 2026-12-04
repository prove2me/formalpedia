-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.clsOf_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:45:41.969483+00:00
-- url     : https://prove2.me/submissions/80c5919b-3606-49ff-bed5-b794670cdcf2

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Theorems.hex_24.hex_28.Thm_Formalism_L2_SG_Pf_PCount_isUp_inv
import Theorems.hex_93.hex_56.Thm_P2M_Formalism_L2_SG_Pf_PCount_det_up__a51701399162
import Theorems.hex_7e.hex_a9.Thm_P2M_Formalism_L2_SG_Pf_PCount_det_lo__b36284fb18a1
import Theorems.hex_7c.hex_b2.Thm_Formalism_L2_SG_Pf_PCount_int_of_mem_kkOrb
import Theorems.hex_43.hex_86.Thm_Formalism_L2_SG_Pf_PCount_cornE_eq
import Theorems.hex_f6.hex_cf.Thm_Formalism_L2_SG_Pf_PCount_toR_map
import Theorems.hex_c0.hex_f8.Thm_Formalism_L2_SG_Pf_PCount_toIntegral_mul_three
import Theorems.hex_fe.hex_9a.Thm_Formalism_L2_SG_Pf_PCount_det_toR_lo
import Theorems.hex_15.hex_88.Thm_Formalism_L2_SG_Pf_PCount_det_toR_up
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4d.hex_97.Thm_Formalism_L2_SG_Pf_AtPt_lo_corner_up
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution {p : PlF D} {Y Y' l ρ l' ρ' : MatP D p} (hl : TieN.IntLow (M p) l) (hρ : TieN.IntUp (M p) ρ)
    (hl' : TieN.IntLow (M p) l') (hρ' : TieN.IntUp (M p) ρ') (h1 : Y' = l * Y * ρ) (h2 : Y = l' * Y' * ρ')
    (s : (D.s.atP p).Ep) :
    clsOf (M p) (Y' + cornE p s) = clsOf (M p) (Y + cornE p s) := by
  have hL : IsLo l := ⟨hl.1, hl.2.1⟩
  have hU : IsUp ρ := ⟨hρ.1, fun a b hab => hρ.2.1 b a hab⟩
  have hL' : IsLo l' := ⟨hl'.1, hl'.2.1⟩
  have hU' : IsUp ρ' := ⟨hρ'.1, fun a b hab => hρ'.2.1 b a hab⟩
  have e1 : Y' + cornE p s = l * (Y + cornE p s) * ρ := by
    rw [h1, Matrix.mul_add, Matrix.add_mul, cornE_eq, Matrix.mul_smul, Matrix.smul_mul, lo_corner_up hL hU]
  have e2 : Y + cornE p s = l' * (Y' + cornE p s) * ρ' := by
    rw [h2, Matrix.mul_add, Matrix.add_mul, cornE_eq, Matrix.mul_smul, Matrix.smul_mul, lo_corner_up hL' hU']
  have hdet : (Y' + cornE p s).det = (Y + cornE p s).det := by
    rw [e1, Matrix.det_mul, Matrix.det_mul, det_lo' hL, det_up' hU, one_mul, mul_one]
  have hint : (∀ a b, (Y' + cornE p s) a b ∈ (M p).R) ↔ (∀ a b, (Y + cornE p s) a b ∈ (M p).R) := by
    constructor
    · intro h; rw [e2]; exact int_of_mem_kkOrb h ⟨l', ρ', hl', hρ', rfl⟩
    · intro h; rw [e1]; exact int_of_mem_kkOrb h ⟨l, ρ, hl, hρ, rfl⟩
  unfold clsOf
  by_cases hc : (∀ a b, (Y + cornE p s) a b ∈ (M p).R) ∧ IsUnit (Y + cornE p s).det
  · have hc' : (∀ a b, (Y' + cornE p s) a b ∈ (M p).R) ∧ IsUnit (Y' + cornE p s).det := ⟨hint.2 hc.1, hdet ▸ hc.2⟩
    rw [dif_pos hc, dif_pos hc']
    congr 1
    apply Eq.symm
    apply Quotient.sound
    have hlR := det_toR_lo (M := M) hl
    have hρR := det_toR_up (M := M) hρ
    have hle : (toR (M := M) l hl.2.2).mulVec (Pi.single (Fin.last D.R.rS) 1) = Pi.single (Fin.last D.R.rS) 1 := by
      funext a
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last D.R.rS)]
      · rw [Pi.single_eq_same, mul_one]
        by_cases ha : a = Fin.last D.R.rS
        · subst ha; rw [Pi.single_eq_same]; exact Subtype.ext (hl.1 _)
        · rw [Pi.single_eq_of_ne ha]; exact Subtype.ext (hl.2.1 a _ (lt_of_le_of_ne (Fin.le_last a) ha))
      · intro b _ hb; rw [Pi.single_eq_of_ne hb, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hρe : ∀ b, ((toR (M := M) ρ hρ.2.2).map (M p).R.subtype)⁻¹ (Fin.last D.R.rS) b =
        if b = Fin.last D.R.rS then 1 else 0 := by
      intro b
      rw [toR_map]
      have hi := isUp_inv hU
      by_cases hb : b = Fin.last D.R.rS
      · subst hb; rw [if_pos rfl]; exact hi.1 _
      · rw [if_neg hb]; exact hi.2 b _ (lt_of_le_of_ne (Fin.le_last b) hb)
    refine ⟨?_⟩
    have key := isoLR (M p) ⟨Matrix.of fun a b => ⟨(Y + cornE p s) a b, hc.1 a b⟩, by
        have : (Matrix.of fun a b => (⟨(Y + cornE p s) a b, hc.1 a b⟩ : (M p).R)).map (M p).R.subtype = Y + cornE p s := rfl
        rw [this]; exact hc.2⟩ (toR l hl.2.2) (toR ρ hρ.2.2) (by rw [hlR]; exact isUnit_one) (by rw [hρR]; exact isUnit_one)
      hle hρe
    have hZ : toR (M := M) l hl.2.2 * toR (Y + cornE p s) hc.1 * toR ρ hρ.2.2 = toR (Y' + cornE p s) hc'.1 := by
      ext a b
      have h3 := congrFun (congrFun (toIntegral_mul_three (M := M) l (Y + cornE p s) ρ hl.2.2 hc.1 hρ.2.2) a) b
      rw [← e1] at h3
      exact h3
    refine cast ?_ key
    congr 1
    unfold matLR
    congr 1
  · have hc' : ¬ ((∀ a b, (Y' + cornE p s) a b ∈ (M p).R) ∧ IsUnit (Y' + cornE p s).det) := by
      rintro ⟨h1', h2'⟩; exact hc ⟨hint.1 h1', hdet ▸ h2'⟩
    rw [dif_neg hc, dif_neg hc']
end Formalism.L2.SG.Pf.PCount
