-- Prove2me | solution 1 for GlobalTheory.CellMaj.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:34:53.325481+00:00
-- url     : https://prove2.me/submissions/470e9590-cf27-475e-9a47-4be92cb3d426

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellConv
import Theorems.hex_b0.hex_1f.Thm_GlobalTheory_CellMaj_haar_stab
import Theorems.hex_31.hex_e0.Thm_GlobalTheory_CellMaj_maj_pair
import Theorems.hex_99.hex_04.Thm_GlobalTheory_CellMaj_bound_pt
import Theorems.hex_4d.hex_ed.Thm_GlobalTheory_CellMaj_meas_pairMaj
import Theorems.hex_d8.hex_ca.Thm_Formalism_FourierDecayAlt_P_B6_gN_nonneg
import Theorems.hex_3a.hex_95.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_G
import Theorems.hex_e3.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_N
import Theorems.hex_ca.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_sigmaF
import Theorems.hex_1f.hex_09.Thm_Formalism_FourierDecayAlt_P_Dx3_cut_meas
import Theorems.hex_e7.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx3_cut_nonneg
import Theorems.hex_44.hex_c1.Thm_Formalism_FourierDecayAlt_P_Dx3_cut_norm
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_d2.hex_52.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_gN_nonneg
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_3d.hex_b8.Thm_GlobalTheory_CellAmp_Model_pairMaj_stabAct
import Theorems.hex_f2.hex_57.Thm_GlobalTheory_CellOrbInt_ae_pairMeas
import Theorems.hex_f5.hex_78.Thm_GlobalTheory_CellOrbInt_ae_quot
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_CellRed_exists_setting
import Theorems.hex_e0.hex_4e.Thm_PI_PolynomialProperness_GN_gN_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellMaj
open Formalism.FourierDecayAlt
namespace GlobalTheory.CellMaj
theorem _root_.solution {k r : ℕ} (L : LocBessel k r) (hk : 1 ≤ k) (hκ : L.κN ≠ ⊤)
    {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hγ : γ ∈ UH (Hpk k r))
    (hpos : 0 < Gf k r L.z L.z' γ) (hmono : C2.IsMonomial (Zhat k r L.z L.z' γ))
    {μR : Measure (Mt k r)} {ν : Measure (PairSp k r)} (hR : IsHaarOn (RStab k r γ) μR) (hQ : IsOrbQuot L γ μR ν)
    {b bN : ℝ} (hbN : 0 ≤ bN)
    (hIN : ∀ a, bN ≤ a → Integrable (fun x : Mt k r => B.gN (Matrix.of x) ^ (-a)) (Formalism.FourierDecayAlt.D.muN k r))
    (h4 : 4 * bN ≤ b / ((5 * (r + 1) ^ 2 : ℕ) : ℝ))
    (hM : 2 * ((r : ℝ) + 1) ^ 2 < b / ((5 * (r + 1) ^ 2 : ℕ) : ℝ) - 2 * bN) :
    Integrable (pairMaj γ b) ν := by
  set M : ℝ := b / ((5 * (r + 1) ^ 2 : ℕ) : ℝ) - 2 * bN with hMdef
  have hM0 : 0 ≤ M := by nlinarith [sq_nonneg ((r : ℝ) + 1)]
  obtain ⟨hRB, hI⟩ := haar_stab L hk hγ hpos hmono hR hM
  have := P.Dx2.OrbJ.sigmaF hRB
  obtain ⟨Bs, hz, hz'⟩ := GlobalTheory.CellRed.exists_setting hk L.hz.1 L.hz'.1 L.hz.2 L.hz'.2
  have hpos' : 0 < Gf k r Bs.z Bs.z' γ := by rw [hz, hz']; exact hpos
  have hmono' : C2.IsMonomial (Zhat k r Bs.z Bs.z' γ) := by rw [hz, hz']; exact hmono
  obtain ⟨K, hK⟩ := bound_pt Bs hγ hpos' hmono' hRB hM0 hI hbN hMdef h4
  have hmaj := (maj_pair L hκ (hIN (b / ((5 * (r + 1) ^ 2 : ℕ) : ℝ) - 3 * bN) (by linarith)) (hIN bN le_rfl)).const_mul K
  set θ : PairSp k r → ℝ := P.Dx3.cut μR M with hθdef
  have hθm : Measurable θ := P.Dx3.cut_meas M
  have hu : IsUnit γ.det := P.Dx2.OrbJ.isUnit_of_G hγ
  have hPm := meas_pairMaj (k := k) (r := r) γ b
  have hP0 : ∀ p, 0 ≤ pairMaj γ b p := fun p => Real.rpow_nonneg (P.B6.gN_nonneg _) _

  have hW := hQ (fun p => ENNReal.ofReal (θ p * pairMaj γ b p)) (ENNReal.measurable_ofReal.comp (hθm.mul hPm))
  have hinner : ∀ᵐ x ∂ν, (∫⁻ a, ENNReal.ofReal (θ (stabAct γ (Matrix.of a) x) * pairMaj γ b (stabAct γ (Matrix.of a) x)) ∂μR)
      = ENNReal.ofReal (pairMaj γ b x) := by
    filter_upwards [GlobalTheory.CellOrbInt.ae_quot L hR hQ] with x hx
    have aR : ∀ᵐ a ∂μR, Matrix.of a ∈ RStab k r γ := by rw [ae_iff]; exact hR.2.2.1
    have e1 : ∀ᵐ a ∂μR, ENNReal.ofReal (θ (stabAct γ (Matrix.of a) x) * pairMaj γ b (stabAct γ (Matrix.of a) x)) =
        ENNReal.ofReal (θ (C6.actR γ (Matrix.of a) x)) * ENNReal.ofReal (pairMaj γ b x) := by
      filter_upwards [aR] with a ha
      rw [GlobalTheory.CellAmp.Model.pairMaj_stabAct γ (Matrix.of a) hu (P.Dx2.OrbJ.isUnit_of_N ha.1) b x,
        ENNReal.ofReal_mul (P.Dx3.cut_nonneg μR M _)]
      rfl
    rw [lintegral_congr_ae e1, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hn := P.Dx3.cut_norm hRB hM0 hI x hx.2.1
    have hint : Integrable (fun a : Mt k r => θ (C6.actR γ (Matrix.of a) x)) μR :=
      Integrable.of_integral_ne_zero (by rw [hn]; exact one_ne_zero)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun a => P.Dx3.cut_nonneg μR M _), hn,
      ENNReal.ofReal_one, one_mul]
  rw [lintegral_congr_ae hinner] at hW

  have hfin : ∫⁻ p, ENNReal.ofReal (θ p * pairMaj γ b p) ∂(pairMeas L) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hmaj.lintegral_lt_top
    filter_upwards [GlobalTheory.CellOrbInt.ae_pairMeas L] with p hp
    refine ENNReal.ofReal_le_ofReal (hK p ?_)
    obtain ⟨h1, h2, h3, h4'⟩ := hp
    refine ⟨?_, h2, ?_, h4'⟩
    · rw [hz]; exact h1
    · rw [hz']; exact h3
  refine ⟨hPm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hP0), ← hW]
  exact hfin
end GlobalTheory.CellMaj
