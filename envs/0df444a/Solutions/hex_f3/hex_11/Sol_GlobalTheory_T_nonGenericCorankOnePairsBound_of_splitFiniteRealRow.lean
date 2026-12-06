-- Prove2me | solution 1 for GlobalTheory.T.nonGenericCorankOnePairsBound_of_splitFiniteRealRow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:58:40.443507+00:00
-- url     : https://prove2.me/submissions/782bf266-4fc0-43ee-b1fc-d674f1f08292

import Mathlib
import Definitions.hex_2b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOnePairsBoundOfSplitFiniteRealRo
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOnePairsBoundOfSplitFiniteRealRoStatement
import Theorems.hex_9f.hex_d0.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_F_pos_facts
import Theorems.hex_8c.hex_04.Thm_Formalism_FourierDecayAlt_P_norm_chain
import Theorems.hex_62.hex_b6.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_card
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
namespace Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
section
open Finset NumberField
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
theorem t_RowNGJoint : RowNGJoint := by
  intro hch C1 C0 A CB CSt Cg CT hCB hCSt hCg hCT hA
  obtain ⟨hc48, hCSS, hRFC, hCCS, hFB, hSB, hMA, hRA, hNorm, hFP, hNR, hES, hNum⟩ := hch
  obtain ⟨Cn, hCn0, hCn⟩ := hNum A CB CSt Cg CT hCB hCSt hCg hCT
  refine ⟨Cn, hCn0, ?_⟩
  intro E _ _ _ τ Rw I H H₁ _ _ _ _ _ _ X r k Cl Nu N P _ B b rd g TT cSt e1 Irat Ire hAbs hGam hNI hFI
    hSz hIn
  obtain ⟨hCl, hAmp, hNo, hPt, hLoc, hMe, hGM, hHt, hTB⟩ := hIn
  have hnum := hCn r _ b rd g TT cSt e1 hSz
  obtain ⟨hf, hb, hrd, hrdb, hg1, hgb, hTT, hTTb, hcSt, hcStb, he1, he12⟩ := hSz
  obtain ⟨hAApos, hddpos⟩ := pos_facts B hNI.1
  have hLam : 0 < abelian₂ rd r k (Fintype.card (InfinitePlace E)) := by
    unfold abelian₂; positivity
  have hrow := hRA hc48 hCSS hRFC hCCS hFB hSB hMA E τ Rw I H H₁ X r k Cl Nu N C1 C0 (A * (r + 1) ^ 2)
    _ _ cSt _ e1 _ (hES C1 C0 A r hA) (by positivity) (one_le_pow₀ hg1) hcSt
    (le_of_lt (mul_pos hLam hAApos)) he1 hAbs hCl hAmp hNo hPt hLoc hMe hGM hHt hTB
  have hnr := hNR hNorm hFP P B rd g r k _ Irat Ire hNI hFI
  unfold PB.Terms.RowNG
  refine le_trans hrow ?_
  rw [hGam]
  generalize Fintype.card (InfinitePlace E) = f at *
  set κ : ℝ := ((2 : ℝ) ^ (k - 2 * r - 5))⁻¹ with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  set S : ℝ := 64 ^ (f * (r + 1)) with hS
  set Pc : ℝ := rd ^ (12 * r * (r + 1) * f) * TT ^ (6 * f) with hPc
  set gA : ℝ := (g ^ f) ^ (A * (r + 1) ^ 2) with hgA
  set ex : ℝ := Real.exp (CB * ((2 * r + 2 : ℕ) : ℝ) ^ 5 * f * Real.log b) with hex
  set vg : ℝ := (rd / 2) ^ (f * (r + 1)) * g ^ (f * (r + 1) * (2 * r + 3)) with hvg
  set dd : ℝ := B.d * B.d' / B.Dstar with hdd
  set AAre : ℝ := abelian₂ rd r k f * B.AA with hAAre
  set EX : ℝ := Real.exp (Cn * ((2 * r + 2 : ℕ) : ℝ) ^ 5 * f * Real.log b) with hEX
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hPc0 : 0 ≤ Pc := by rw [hPc]; positivity
  have hgA0 : 0 ≤ gA := by rw [hgA]; positivity
  have hex0 : 0 ≤ ex := by rw [hex]; positivity
  have hF : 0 ≤ S * κ * cSt * e1 * Pc * gA * ex := by positivity
  calc B.Gam1 * (S * (κ * cSt * AAre * e1 * Pc * gA * (ex * Ire)))
      = (S * κ * cSt * e1 * Pc * gA * ex) * (B.Gam1 * AAre * Ire) := by ring
    _ ≤ (S * κ * cSt * e1 * Pc * gA * ex) * (vg * dd) := mul_le_mul_of_nonneg_left hnr hF
    _ = κ * (S * (cSt * e1 * Pc * gA * ex) * vg) * dd := by ring
    _ ≤ κ * EX * dd := by
        apply mul_le_mul_of_nonneg_right _ hddpos.le
        exact mul_le_mul_of_nonneg_left hnum hκ0
end
end Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.F
end
section
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt
theorem line_norm_joint : Formalism.FourierDecayAlt.PN.RowNGJoint := HermitianFormNormLemmas.F.t_RowNGJoint
end Formalism.FourierDecayAlt.P
end
section
namespace Formalism.FourierDecayAlt.Final
end Formalism.FourierDecayAlt.Final
end
section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.RowsOther
open Formalism.FourierDecayAlt
section Gen
variable {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : PB.Terms τ Rw I H H₁)
section NG
variable {E : Type} [Field E] [NumberField E] {r : ℕ} {Cl Nu : Type} (N : PN.NGData τ E r Cl Nu)
theorem ngInputs_iff (k f C1 C0 A : ℕ) (CB b rd g TT cSt AAre e1 Ire : ℝ) :
    PN.NGInputs X N k f C1 C0 A CB b rd g TT cSt AAre e1 Ire ↔
      NGFin X N k f C1 C0 rd g TT AAre e1 ∧ NGReal X N f A CB b cSt Ire := by
  unfold PN.NGInputs NGFin NGReal
  tauto
end NG
end Gen
end Formalism.L2.SG.RowsOther
end
end
section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.RowsOther
open Formalism.FourierDecayAlt
end Formalism.L2.SG.RowsOther
end
end
section
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
open Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic GlobalTheory.NGRow
namespace GlobalTheory.NGRow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.NGRow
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
open Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic GlobalTheory.NGRow
set_option maxHeartbeats 1000000
theorem solution : NGCut2P → RowNGP := by
  first | exact @GlobalTheory.NGRow.rowNG_of_cut2P | exact GlobalTheory.NGRow.rowNG_of_cut2P | (intros; apply GlobalTheory.NGRow.rowNG_of_cut2P <;> assumption)
