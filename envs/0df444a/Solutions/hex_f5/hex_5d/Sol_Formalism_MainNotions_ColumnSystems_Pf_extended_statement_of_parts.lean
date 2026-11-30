-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.extended_statement_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:56:02.655248+00:00
-- url     : https://prove2.me/submissions/9c5073cf-5073-499e-9777-24db1f19f421

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_31.hex_02.Def_Formalism_PolynomialDimension_MultinomialKLog
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Theorems.hex_b4.hex_80.Thm_Formalism_MainNotions_ColumnSystems_Pf_kapP_nonneg
import Theorems.hex_04.hex_57.Thm_Formalism_MainNotions_ColumnSystems_Pf_Ne_pos
import Theorems.hex_c9.hex_e4.Thm_Formalism_CountingSumsFrames_Top_shareProd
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Ct Cc H : ℝ} (hCm : 0 ≤ Cm) (hCk : 0 ≤ Ckap)
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (hRk : RkAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) (hL1 : PartnersToFactorsAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc)
    (hLift : LiftAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc)
    (hA2 : ExtendedModelRank D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc) :
    HerrExtensionClass D C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Ct Cc := by
  intro X _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w hS hH hc Dj kT hDj hcD e he
  have hD1 : D1num X := ⟨hS.1.prime, hS.1.five_le, hS.1.two_le, hS.1.even⟩
  have hs := hstd X hD1 hH hc
  have hkap := kapP_nonneg hs hCm hCk
  have hm0 : 0 ≤ X.m0 Cm := by
    have hk : 0 ≤ X.k := by unfold Loc.k; positivity
    have hQ : 0 ≤ X.Q := by unfold Loc.Q; positivity
    unfold Loc.m0 m0G4 m1G4; positivity
  have hNe : 0 < gaussianNumber (X.p ^ X.n') (X.m + 1) :=
    Ne_pos (by have := hS.1.five_le; omega) (by have := hS.1.two_le; omega) (by omega)

  choose L₁ hL₁ using fun j => (hDj j).2.2
  have hF : ∀ j, BlockDiag X.p (segForm O X.p X.m (X.seg C0 CE1 CE2 j)) (Lj O C0 CE1 CE2 Cm X j)
      (Module.finrank O (L₁ j)) (Dj j) := fun j =>
    hL1 X W Qq O Kf ι σ jO w hS hH hc j (Dj j) (L₁ j) (hDj j).1 (hL₁ j).1
  have hT := hLift X W Qq O Kf ι σ jO w hS hH hc Dj (fun j => Module.finrank O (L₁ j)) (fun j => (hDj j).1) hF hcD e he
  refine ⟨∏ j, Module.finrank O (L₁ j), ?_, hT⟩
  have hrank := hA2 X W Qq O Kf ι σ jO w hS hH hc (X.m0 Cm) hm0
  have hg : ∀ j, (1 - kT j) * (rkj O C0 CE1 CE2 Cm X j : ℝ) ≤ (Module.finrank O (L₁ j) : ℝ) := fun j => by
    have := (hL₁ j).2
    rwa [hRk X W Qq O Kf ι σ jO w hS hH hc j] at this
  have hdim : (0 : ℝ) ≤ (dimHH (m := X.m) Kf X.TT X.aT X.bT : ℝ) := Nat.cast_nonneg _
  have hsum : 0 ≤ ∑ j, kT j := Finset.sum_nonneg fun j _ => (hDj j).2.1
  rw [div_le_iff₀ hNe]
  by_cases hall : ∀ j, kT j ≤ 1
  · by_cases hs1 : ∑ j, kT j ≤ 1
    · have hsp := Formalism.CountingSumsFrames.Top.shareProd (numSeg X.TT) kT (fun j => Module.finrank O (L₁ j))
        (fun j => rkj O C0 CE1 CE2 Cm X j) (fun j => ⟨(hDj j).2.1, hall j⟩) hg
      have hrank' : (1 - X.kapP C0 CE1 CE2 Cm Ckap) * (dimHH (m := X.m) Kf X.TT X.aT X.bT : ℝ) ≤
          gaussianNumber (X.p ^ X.n') (X.m + 1) * ((∏ j, rkj O C0 CE1 CE2 Cm X j : ℕ) : ℝ) := by
        push_cast
        exact hrank
      have h1 : (1 - ∑ j, kT j) * ((1 - X.kapP C0 CE1 CE2 Cm Ckap) * (dimHH (m := X.m) Kf X.TT X.aT X.bT : ℝ)) ≤
          (1 - ∑ j, kT j) * (gaussianNumber (X.p ^ X.n') (X.m + 1) * ((∏ j, rkj O C0 CE1 CE2 Cm X j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hrank' (by linarith)
      have h2 : gaussianNumber (X.p ^ X.n') (X.m + 1) * ((1 - ∑ j, kT j) * ((∏ j, rkj O C0 CE1 CE2 Cm X j : ℕ) : ℝ)) ≤
          gaussianNumber (X.p ^ X.n') (X.m + 1) * ((∏ j, Module.finrank O (L₁ j) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsp hNe.le
      have h3 : 0 ≤ (∑ j, kT j) * X.kapP C0 CE1 CE2 Cm Ckap * (dimHH (m := X.m) Kf X.TT X.aT X.bT : ℝ) := by positivity
      nlinarith [h1, h2, h3]
    · have h0 : (1 - X.kapP C0 CE1 CE2 Cm Ckap - ∑ j, kT j) ≤ 0 := by linarith [not_le.mp hs1]
      have h1 : (1 - X.kapP C0 CE1 CE2 Cm Ckap - ∑ j, kT j) * (dimHH (m := X.m) Kf X.TT X.aT X.bT : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0 hdim
      have h2 : (0 : ℝ) ≤ ((∏ j, Module.finrank O (L₁ j) : ℕ) : ℝ) * gaussianNumber (X.p ^ X.n') (X.m + 1) := by positivity
      linarith
  · push Not at hall
    obtain ⟨j0, hj0⟩ := hall
    have hle : kT j0 ≤ ∑ j, kT j := Finset.single_le_sum (fun j _ => (hDj j).2.1) (Finset.mem_univ j0)
    have h0 : (1 - X.kapP C0 CE1 CE2 Cm Ckap - ∑ j, kT j) ≤ 0 := by linarith
    have h1 : (1 - X.kapP C0 CE1 CE2 Cm Ckap - ∑ j, kT j) * (dimHH (m := X.m) Kf X.TT X.aT X.bT : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h0 hdim
    have h2 : (0 : ℝ) ≤ ((∏ j, Module.finrank O (L₁ j) : ℕ) : ℝ) * gaussianNumber (X.p ^ X.n') (X.m + 1) := by positivity
    linarith
end Formalism.MainNotions.ColumnSystems.Pf
