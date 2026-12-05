-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.nu_not_class_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:02:31.115178+00:00
-- url     : https://prove2.me/submissions/15037508-db00-41b0-a763-e1498f33199f

import Definitions.hex_28.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhase
import Definitions.hex_58.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPh
import Definitions.hex_03.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOrb
import Definitions.hex_73.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefVol
import Definitions.hex_81.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefFinal
import Theorems.hex_c7.hex_66.Thm_Formalism_L2_SG_Pf_AtPt_isLo_mul
import Theorems.hex_9b.hex_bf.Thm_Formalism_L2_SG_Pf_AtPt_isUp_mul
import Theorems.hex_eb.hex_5e.Thm_Formalism_L2_SG_Pf_AtPt_sgF_sgF
import Theorems.hex_37.hex_4f.Thm_Formalism_L2_SG_Pf_FCount_nuNotCls_of
import Theorems.hex_5d.hex_b9.Thm_Formalism_L2_SG_Pf_LMK_blkTop_nonTop
import Theorems.hex_11.hex_83.Thm_Formalism_L2_SG_Pf_LMK_modPt_of_blocks
import Theorems.hex_68.hex_03.Thm_Formalism_L2_SG_Pf_LMK_nSh_unit
import Theorems.hex_6a.hex_2c.Thm_Formalism_L2_SG_Pf_LMK_tMod_eq
import Theorems.hex_bd.hex_fd.Thm_Formalism_L2_SG_Pf_LMK_tauZero_of_not_split
import Theorems.hex_33.hex_b1.Thm_Formalism_L2_SG_Pf_PCount_bdM_mul
import Theorems.hex_3d.hex_7e.Thm_Formalism_L2_SG_Pf_PCount_bdM_one
import Theorems.hex_24.hex_28.Thm_Formalism_L2_SG_Pf_PCount_isUp_inv
import Theorems.hex_6c.hex_a6.Thm_Formalism_L2_SG_Pf_PCount_pSt_same
import Theorems.hex_96.hex_4c.Thm_Formalism_L2_SG_Pf_PCount_zzpSgn_orb
import Theorems.hex_be.hex_71.Thm_Formalism_L2_SG_Pf_modPt_blocks
import Theorems.hex_0f.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gS_pos
import Theorems.hex_c6.hex_d1.Thm_P2M_Formalism_L2_SG_Pf_AtPt_modMat_apply__edd43e0bfb98
import Theorems.hex_93.hex_56.Thm_P2M_Formalism_L2_SG_Pf_PCount_det_up__a51701399162
import Theorems.hex_50.hex_c0.Thm_PI_SupportDatumW_mapBlocks_snd
import Theorems.hex_6e.hex_02.Thm_PI_SupportDatumW_modBlocks_some
import Theorems.hex_a7.hex_ea.Thm_PI_SupportDatumW_twist_one_pow
import Theorems.hex_09.hex_cc.Thm_PI_SupportDatumW_twist_sq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.Pf.AtPt
open Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
end Formalism.L2.SG.Pf.AtPt
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section BlockList
variable {K : Type*} [Zero K]
theorem pSt_interval (bs : List (K × ℕ)) (i j : ℕ) (hi : i < (bs.map Prod.snd).sum)
    (h1 : pSt bs i ≤ j) (h2 : j < pSt bs i + pSz bs i) :
    pSt bs j = pSt bs i ∧ pSz bs j = pSz bs i ∧ pTau bs j = pTau bs i := by
  induction bs generalizing i j with
  | nil => simp at hi
  | cons b bs ih =>
    obtain ⟨t, s⟩ := b
    simp only [List.map_cons, List.sum_cons] at hi
    by_cases hi' : i < s
    · have hst : pSt ((t, s) :: bs) i = 0 := by simp [pSt, hi']
      have hsz : pSz ((t, s) :: bs) i = s := by simp [pSz, hi']
      rw [hst, hsz] at h2
      have hj : j < s := by omega
      simp [pSt, pSz, pTau, hi', hj]
    · have hst : pSt ((t, s) :: bs) i = s + pSt bs (i - s) := by simp [pSt, hi']
      have hsz : pSz ((t, s) :: bs) i = pSz bs (i - s) := by simp [pSz, hi']
      rw [hst] at h1 h2
      rw [hsz] at h2
      have hj : ¬ j < s := by omega
      obtain ⟨e1, e2, e3⟩ := ih (i - s) (j - s) (by omega) (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩ <;> simp [pSt, pSz, pTau, hj, hi', e1, e2, e3]
end BlockList
end Formalism.L2.SG.Pf.PCount
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section BlockList
variable {K : Type*} [Zero K]
theorem pSt_pSig (bs : List (K × ℕ)) (i : ℕ) (hi : i < (bs.map Prod.snd).sum) :
    pSt bs (pSig bs i) = pSt bs i := by
  obtain ⟨b1, b2, b3, -, -⟩ := pBlock bs i hi
  exact (pSt_interval bs i (pSig bs i) hi (by omega) (by omega)).1
end BlockList
end Formalism.L2.SG.Pf.PCount
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section BlockList
variable {K : Type*} [Zero K]
theorem sameBlock_iff {E' : Type} [CommRing E'] (bs : List (E'ˣ × ℕ+)) (cs : List (K × ℕ))
    (hsz : bs.map (fun x => (x.2 : ℕ)) = cs.map Prod.snd) (a b : ℕ) (ha : a < (cs.map Prod.snd).sum)
    (hb : b < (cs.map Prod.snd).sum) : Loc.sameBlock bs a b = true ↔ pSt cs a = pSt cs b := by
  induction bs generalizing cs a b with
  | nil =>
    cases cs with
    | nil => simp at ha
    | cons c cs => simp at hsz
  | cons x bs ih =>
    cases cs with
    | nil => simp at hsz
    | cons c cs =>
      obtain ⟨u, s⟩ := x
      obtain ⟨t, s'⟩ := c
      simp only [List.map_cons, List.cons.injEq] at hsz
      obtain ⟨hs, hrest⟩ := hsz
      simp only [List.map_cons, List.sum_cons] at ha hb
      have s1 : 1 ≤ s' := by rw [← hs]; exact s.2
      simp only [Loc.sameBlock, pSt]
      rw [hs]
      by_cases ha' : a < s' <;> by_cases hb' : b < s'
      · simp [ha', hb']
      · simp only [ha', hb', if_true, if_false]; simp [ha', hb']; omega
      · simp only [ha', hb', if_true, if_false]; simp [ha', hb']; omega
      · simp only [ha', hb', if_false]
        have hx := ih cs hrest (a - s') (b - s') (by omega) (by omega)
        simp only [not_lt.1 ha', not_lt.1 hb', and_self, decide_true, Bool.true_and, decide_false, Bool.false_or,
          and_false, Bool.false_and, true_and]
        rw [hx]
        constructor <;> intro h <;> omega
end BlockList
end Formalism.L2.SG.Pf.PCount
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Decomp
variable {D : Formalism.BasicNotions.D7}
theorem inOrbP_of_orb {δ : ∀ p : PlF D, (D.s.atP p).Fp} {T T' : ℕ} {p : PlF D} {w : Point D.host.E (D.R.rS + 1)}
    {w₀ : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)} (hw₀ : modPt δ T T' p w = some w₀) {Y : MatP D p}
    (h : ∃ uL uU : MatP D p, (∀ a, uL a a = 1 ∧ uU a a = 1) ∧ (∀ a b, a < b → uL a b = 0 ∧ uU b a = 0) ∧
      Y = uL * modMat δ T T' p w * uU) : InOrbP δ T T' p w Y := by
  obtain ⟨uL, uU, hd, hz, hY⟩ := h
  have hL : IsLo uL := ⟨fun a => (hd a).1, fun a b hab => (hz a b hab).1⟩
  have hU : IsUp uU := ⟨fun a => (hd a).2, fun a b hab => (hz a b hab).2⟩
  have hsum : (w.1.map Prod.snd).sum = D.R.rS + 1 := w.2.2
  have hbs : ∀ b ∈ w.1, 1 ≤ b.2 := fun b hb => (w.2.1 b hb).2
  set blk : Fin (D.R.rS + 1) → ℕ := fun a => pSt w.1 a.val with hblk
  set σ := sgF w
  have hσσ : ∀ a, σ (σ a) = a := sgF_sgF w
  have hσblk : ∀ a, blk (σ a) = blk a := fun a => pSt_pSig w.1 a.val (by rw [hsum]; exact a.2)
  have hτ : ∀ a b, blk a = blk b → pSz w.1 a.val = pSz w.1 b.val ∧ pTau w.1 a.val = pTau w.1 b.val :=
    fun a b h => pSt_same w.1 hbs a.val b.val (by rw [hsum]; exact a.2) (by rw [hsum]; exact b.2) h
  have hrev : ∀ a b, blk a = blk b → a < b → σ b < σ a := by
    intro a b hab hlt
    obtain ⟨-, -, ea, -, -⟩ := pBlock w.1 a.val (by rw [hsum]; exact a.2)
    obtain ⟨-, -, eb, -, -⟩ := pBlock w.1 b.val (by rw [hsum]; exact b.2)
    have hs := (hτ a b hab).1
    have h1 : blk a = blk b := hab
    simp only [hblk] at h1
    show (σ b).val < (σ a).val
    simp only [σ, sgF]
    have : a.val < b.val := hlt
    omega
  set W := modMat δ T T' p w
  have hW : ∀ a b, W a b = if b = σ a then
      blkMod δ T T' p (1 + pSt w.1 a.val) (pSz w.1 a.val) (pTau w.1 a.val) else 0 := fun a b => modMat_apply' δ T T' p w a b
  set β : MatP D p := bdM blk uU
  set β' : MatP D p := Matrix.of fun a b => β (σ a) (σ b)
  have hβU : IsUp β := by
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · simp only [β, bdM, Matrix.of_apply, if_true, hU.1]
    · simp only [β, bdM, Matrix.of_apply]; split_ifs <;> simp [hU.2 a b hab]
  have hβ'L : IsLo β' := by
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · simp only [β', Matrix.of_apply]; exact hβU.1 _
    · simp only [β', β, bdM, Matrix.of_apply]
      split_ifs with hb
      · rw [hσblk, hσblk] at hb
        exact hU.2 _ _ (hrev a b hb hab)
      · rfl
  have hWβ : W * β = β' * W := by
    ext a b
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ a), Finset.sum_eq_single (σ b)]
    · rw [hW a (σ a), if_pos rfl, hW (σ b) b, if_pos (hσσ b).symm]
      simp only [β', Matrix.of_apply, hσσ, β, bdM]
      split_ifs with hb
      · have hab : blk a = blk (σ b) := (hσblk a).symm.trans (hb.trans (hσblk b).symm)
        obtain ⟨e1, e2⟩ := hτ a (σ b) hab
        have e0 : pSt w.1 a.val = pSt w.1 (σ b).val := hab
        rw [e0, e1, e2]; ring
      · rw [mul_zero, zero_mul]
    · intro c _ hc; rw [hW c b, if_neg (fun h => hc (by rw [h, hσσ])), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; rw [hW a c, if_neg hc, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hβdet : IsUnit β.det := by rw [det_up' hβU]; exact isUnit_one
  have hβblk : ∀ a c, blk a ≠ blk c → β a c = 0 := fun a c h => by simp [β, bdM, h]
  have hβi : bdM blk β⁻¹ = β⁻¹ := by
    have h1 := bdM_mul blk β β⁻¹ hβblk
    rw [Matrix.mul_nonsing_inv _ hβdet, bdM_one] at h1
    calc bdM blk β⁻¹ = β⁻¹ * (β * bdM blk β⁻¹) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hβdet, Matrix.one_mul]
      _ = β⁻¹ := by rw [← h1, Matrix.mul_one]
  have hβiblk : ∀ a c, blk a ≠ blk c → β⁻¹ a c = 0 := fun a c h => by
    rw [← hβi]; simp [bdM, h]
  obtain ⟨n, hn⟩ : ∃ n : MatP D p, n = β⁻¹ * uU := ⟨_, rfl⟩
  have hn1 : bdM blk n = 1 := by
    rw [hn, bdM_mul blk β⁻¹ uU hβiblk]
    show β⁻¹ * β = 1
    exact Matrix.nonsing_inv_mul _ hβdet
  have hnU : IsUp n := by rw [hn]; exact isUp_mul (isUp_inv hβU) hU
  have huU : uU = β * n := by
    rw [hn, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hβdet, Matrix.one_mul]
  have hY2 : Y = (uL * β') * W * n := by
    rw [hY, huU]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W β n, hWβ]
    simp only [Matrix.mul_assoc]
  have hLβ : IsLo (uL * β') := isLo_mul hL hβ'L
  have hsz : w₀.blocks.map (fun x => (x.2 : ℕ)) = w.1.map Prod.snd := by
    have h1 := modPt_blocks δ T T' p w w₀ hw₀
    have h2 := congrArg (List.map Prod.snd) h1
    simp only [List.map_map] at h2
    rw [PI.SupportDatumW.mapBlocks_snd] at h2
    exact h2
  refine ⟨w₀, hw₀, (fun x => (uL * β') x.1.1 x.1.2, fun y => n y.1.1 y.1.2), ?_⟩
  rw [hY2]
  congr 2
  · ext a b
    simp only [Loc.uLow]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, hLβ.1]
    · rw [if_neg hab]
      by_cases hlt : b < a
      · rw [dif_pos hlt]
      · rw [dif_neg hlt]
        exact hLβ.2 a b (lt_of_le_of_ne (not_lt.1 hlt) hab)
  · ext a b
    simp only [Loc.uUp]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl]
      have := congrFun (congrFun hn1 a) a
      simpa [bdM] using this
    · rw [if_neg hab]
      by_cases hc : a < b ∧ Loc.sameBlock w₀.blocks a b = false
      · rw [dif_pos hc]
      · rw [dif_neg hc]
        by_cases hlt : a < b
        · have hsb : Loc.sameBlock w₀.blocks a b = true := by
            by_contra hf; exact hc ⟨hlt, by simpa using hf⟩
          have hb' := (sameBlock_iff w₀.blocks w.1 hsz a.val b.val (by rw [hsum]; exact a.2)
            (by rw [hsum]; exact b.2)).1 hsb
          have := congrFun (congrFun hn1 a) b
          simp only [bdM, Matrix.of_apply] at this
          rw [if_pos hb', Matrix.one_apply_ne hab] at this
          exact this
        · exact hnU.2 b a (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hab))
end Decomp
end Formalism.L2.SG.Pf.PCount
end
end
section
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
namespace Formalism.L2.SG.Pf.LMK
section Local
variable {D : Formalism.BasicNotions.D7}
end Local
end Formalism.L2.SG.Pf.LMK
end
end
section
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
namespace Formalism.L2.SG.Pf.LMK
section Local
variable {D : Formalism.BasicNotions.D7}
end Local
end Formalism.L2.SG.Pf.LMK
end
end
section
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
namespace Formalism.L2.SG.Pf.LMK
section Local
variable {D : Formalism.BasicNotions.D7}
end Local
end Formalism.L2.SG.Pf.LMK
end
end
section
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
namespace Formalism.L2.SG.Pf.LMK
section Local
variable {D : Formalism.BasicNotions.D7}
end Local
end Formalism.L2.SG.Pf.LMK
end
end
section
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
namespace Formalism.L2.SG.Pf.LMK
section Local
variable {D : Formalism.BasicNotions.D7}
end Local
end Formalism.L2.SG.Pf.LMK
end
end
section
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
namespace Formalism.L2.SG.Pf.LMK
section Local
variable {D : Formalism.BasicNotions.D7}
end Local
end Formalism.L2.SG.Pf.LMK
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Decomp
variable {D : Formalism.BasicNotions.D7}
theorem exists_shift_gen (p : PlF D) (c : (D.s.atP p).Ep) (hns : (D.s.atP p).split = none → IsUnit c) :
    ∃ n : Fin 3, IsUnit (c + (((n : Fin 3) : ℕ) : (D.s.atP p).Ep)) := by
  rcases hs : (D.s.atP p).split with _ | sg
  · exact ⟨0, by simpa using hns hs⟩
  · have := (D.s.atP p).char0
    by_contra H
    push Not at H
    have key : ∀ n : ℕ, n < 3 → (sg.e c).1 + n = 0 ∨ (sg.e c).2 + n = 0 := by
      intro n hn
      have h1 := H ⟨n, hn⟩
      simp only at h1
      rw [← MulEquiv.isUnit_map sg.e.toRingEquiv.toMulEquiv] at h1
      simp only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, AlgEquiv.coe_ringEquiv, map_add, map_natCast,
        Prod.isUnit_iff, Prod.fst_add, Prod.snd_add, Prod.fst_natCast, Prod.snd_natCast, isUnit_iff_ne_zero, not_and_or,
        not_not] at h1
      exact h1
    have h0 := key 0 (by norm_num)
    have h1 := key 1 (by norm_num)
    have h2 := key 2 (by norm_num)
    push_cast at h0 h1 h2
    have o1 : (1 : (D.s.atP p).Fp) ≠ 0 := one_ne_zero
    have o2 : (2 : (D.s.atP p).Fp) ≠ 0 := two_ne_zero
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    all_goals first
      | exact o1 (by linear_combination h1 - h0)
      | exact o2 (by linear_combination h2 - h0)
      | exact o1 (by linear_combination h2 - h1)
end Decomp
end Formalism.L2.SG.Pf.PCount
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Decomp
variable {D : Formalism.BasicNotions.D7}
theorem modBlocks_full {δ : ∀ p : PlF D, (D.s.atP p).Fp} (T T' : ℕ) (p : PlF D) (hδ : δ p ≠ 0) :
    ∀ (a : ℕ) (l : List (D.host.E × ℕ)), (∀ b ∈ l, b.1 ≠ 0 ∧ 1 ≤ b.2) →
      ∃ l', modBlocks (blkTop δ T T' p) a l = some l'
  | a, [], _ => ⟨[], rfl⟩
  | a, (t, s) :: rest, hb => by
    have h1 := hb (t, s) List.mem_cons_self
    have hu : IsUnit (blkTop δ T T' p a s t) := by
      by_cases hnt : a + s - 1 = D.R.rS + 1 ∧ s = 1
      · have hx : ∃ n : Fin 3, IsUnit (blkMod δ T T' p a s t + (((n : Fin 3) : ℕ) : (D.s.atP p).Ep)) := by
          refine exists_shift_gen p _ fun hs => ?_
          unfold blkMod
          rw [if_pos hnt, LMK.tauZero_of_not_split hs, sub_zero, LMK.tMod_eq]
          exact (LMK.isUnit_ιE p h1.1).mul (LMK.isUnit_hF p hδ _ _)
        unfold blkTop
        rw [if_pos hnt]
        exact LMK.nSh_unit hx
      · rw [LMK.blkTop_nonTop δ T T' p hnt]
        exact (LMK.isUnit_ιE p h1.1).mul (LMK.isUnit_hF p hδ _ _)
    obtain ⟨l', hl'⟩ := modBlocks_full T T' p hδ (a + s) rest fun b hb' => hb b (List.mem_cons_of_mem _ hb')
    have hs0 : 0 < s := by omega
    have e : modBlocks (blkTop δ T T' p) a ((t, s) :: rest) = some ((hu.unit, ⟨s, hs0⟩) :: l') := by
      simp only [modBlocks]
      rw [dif_pos ⟨hu, hs0⟩, hl']
      rfl
    exact ⟨_, e⟩
end Decomp
end Formalism.L2.SG.Pf.PCount
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Decomp
variable {D : Formalism.BasicNotions.D7}
theorem modPt_full {δ : ∀ p : PlF D, (D.s.atP p).Fp} (T T' : ℕ) (p : PlF D) (hδ : δ p ≠ 0)
    (w : Point D.host.E (D.R.rS + 1)) : ∃ a, modPt δ T T' p w = some a := by
  obtain ⟨l, hl⟩ := modBlocks_full T T' p hδ 1 w.1 w.2.1
  have hs : (l.map (fun b => (b.2 : ℕ))).sum = D.R.rS + 1 := by
    have h1 := PI.SupportDatumW.modBlocks_some _ _ _ _ hl
    have h2 : l.map (fun b => (b.2 : ℕ)) = (l.map (fun x => ((x.1 : (D.s.atP p).Ep), (x.2 : ℕ)))).map Prod.snd := by
      simp
    rw [h2, h1, PI.SupportDatumW.mapBlocks_snd]
    exact w.2.2
  exact ⟨_, LMK.modPt_of_blocks hl hs⟩
end Decomp
end Formalism.L2.SG.Pf.PCount
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Decomp
variable {D : Formalism.BasicNotions.D7}
theorem inOrbZ_holds (Zd : LocDat D) (u u' : D.what₂.Word) : InOrbZ Zd u u' := by
  intro w Z hZ p
  obtain ⟨w₀, hw₀⟩ := modPt_full (D.mem u).A.T (D.mem u').A.T p (Zd.agree p).2.1 w
  exact inOrbP_of_orb hw₀ (zzpSgn_orb Zd u u' hZ p)
end Decomp
end Formalism.L2.SG.Pf.PCount
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
theorem solution : FCount.NuNotCls M δ u u' F0 what₂ := by
  exact FCount.nuNotCls_of (fun Zd => PCount.inOrbZ_holds Zd u u')
