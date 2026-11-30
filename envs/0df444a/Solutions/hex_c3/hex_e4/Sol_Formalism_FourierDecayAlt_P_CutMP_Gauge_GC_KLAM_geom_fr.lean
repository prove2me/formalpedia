-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM.geom_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:40:01.594158+00:00
-- url     : https://prove2.me/submissions/081b0f94-1da1-4476-8a27-71bcdcd3b6f3

import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_32.hex_b1.Def_Lemmata_GeneralBFactSecondAltForm_Imports
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
import Theorems.hex_f6.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_inv_mul_uh
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_4a.hex_af.Thm_Formalism_FourierDecayAlt_P_FrameEntries_inv_mul_uh
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ed.hex_24.Thm_Formalism_FourierDecayAlt_P_Qx8_GGl_pos
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P_Qx8_fvec_last
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_a2.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_conj
import Theorems.hex_d5.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_mulVec
import Theorems.hex_a5.hex_b4.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mulVec_uh
import Theorems.hex_37.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mul_uh
import Theorems.hex_ec.hex_99.Thm_Formalism_FourierDecayAlt_P_Qx8_orth_unit
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_26.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_add_right__6879cf36a61e
import Theorems.hex_69.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_self__1fb92c1e2c1d
import Theorems.hex_5b.hex_91.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_right__34189a3fdce0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx8
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z') {g : Q.Mx k r} (hg : g ∈ Q.Glev k r (Fin.last r))
    (hne : Q.GGl k r z z' g ≠ 0) {m : ℕ} {Fr : Fin m → Fin (2 * r + k + 1) → ℂ}
    (hFr : Q.IsFrameOf k r [g⁻¹ *ᵥ z, z'] Fr) :
    ∃ (e' f : Fin (2 * r + k + 1) → ℂ) (s c s₂ c₂ : ℂ), s ≠ 0 ∧ s₂ ≠ 0 ∧
      e' = s • (g⁻¹ *ᵥ z + c • z') ∧ f = s₂ • (z' + c₂ • (g⁻¹ *ᵥ z)) ∧
      (inWb k r e' ∧ herm (Hpk k r) e' z' = 0 ∧ herm (Hpk k r) e' e' = 1) ∧
      (inWb k r (g *ᵥ f) ∧ herm (Hpk k r) (g *ᵥ f) z = 0 ∧ herm (Hpk k r) (g *ᵥ f) (g *ᵥ f) = 1) ∧
      Q.IsFrameOf k r [z', e'] Fr ∧ Q.IsFrameOf k r [z, g *ᵥ f] (fun a => g *ᵥ Fr a) := by
  have hpos := GGl_pos hz hz' hT hT' hg hne
  set y := g⁻¹ *ᵥ z with hy
  have hgy : g *ᵥ y = z := inv_mulVec_uh hg.1 z
  have hginv : g⁻¹ ∈ Q.Glev k r (Fin.last r) := by
    refine ⟨WeylGroupFacts.uh_inv hg.1, fun a ha => ⟨?_, ?_⟩⟩
    · conv_lhs => rw [← (hg.2 a ha).1]
      rw [Matrix.mulVec_mulVec, inv_mul_uh hg.1, Matrix.one_mulVec]
    · conv_lhs => rw [← (hg.2 a ha).2]
      rw [Matrix.mulVec_mulVec, inv_mul_uh hg.1, Matrix.one_mulVec]
  have hyW : inWb k r y := inWb_mulVec hginv hz
  have hyy : herm (Hpk k r) y y = -((Tz k r z : ℝ) : ℂ) := by
    rw [← herm_self', ← hgy, herm_UH hg.1]
  have hζ : herm (Hpk k r) z' y = Q.zetaL k r z z' (Fin.last r) g := by
    unfold Q.zetaL
    rw [fvec_last, fvec_last, ← hgy, herm_UH hg.1]
  have hG1 : 0 < Complex.normSq (herm (Hpk k r) z' y) - Tz k r z' * Tz k r z := by
    rw [hζ, mul_comm]; exact hpos
  have hG2 : 0 < Complex.normSq (herm (Hpk k r) y z') - Tz k r z * Tz k r z' := by
    rw [← herm_conj, hζ]
    have : Complex.normSq (star (Q.zetaL k r z z' (Fin.last r) g)) =
        Complex.normSq (Q.zetaL k r z z' (Fin.last r) g) := Complex.normSq_conj _
    rw [this]; exact hpos
  obtain ⟨e', s, c, hs, he', he'W, he'z, he'e⟩ := orth_unit hyW hz' hT' hyy (herm_self' z') hG2
  obtain ⟨f, s₂, c₂, hs₂, hf, hfW, hfy, hff⟩ := orth_unit hz' hyW hT (herm_self' z') hyy hG1
  have hBz : ∀ a, herm (Hpk k r) (Fr a) z' = 0 := fun a => hFr.2.2 a z' (by simp)
  have hBy : ∀ a, herm (Hpk k r) (Fr a) y = 0 := fun a => hFr.2.2 a y (by simp)
  have hBe : ∀ a, herm (Hpk k r) (Fr a) e' = 0 := by
    intro a
    rw [he', herm_smul_right', herm_add_right', herm_smul_right', hBz, hBy]; simp
  have hBf : ∀ a, herm (Hpk k r) (Fr a) f = 0 := by
    intro a
    rw [hf, herm_smul_right', herm_add_right', herm_smul_right', hBz, hBy]; simp
  refine ⟨e', f, s, c, s₂, c₂, hs, hs₂, he', hf, ⟨he'W, he'z, he'e⟩, ⟨inWb_mulVec hg hfW, ?_, ?_⟩, ⟨hFr.1, hFr.2.1, ?_⟩,
    ⟨fun a => inWb_mulVec hg (hFr.1 a), ?_, ?_⟩⟩
  · rw [← hgy, herm_UH hg.1, hfy]
  · rw [herm_UH hg.1, hff]
  · intro a v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hBz a
    · exact hBe a
  · intro a b
    rw [herm_UH hg.1]; exact hFr.2.1 a b
  · intro a v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · conv_lhs => rw [← hgy]
      rw [herm_UH hg.1]; exact hBy a
    · rw [herm_UH hg.1]; exact hBf a
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
