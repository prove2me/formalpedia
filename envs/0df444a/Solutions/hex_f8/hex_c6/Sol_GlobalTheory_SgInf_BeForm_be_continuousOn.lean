-- Prove2me | solution 1 for GlobalTheory.SgInf.BeForm.be_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:48:09.079584+00:00
-- url     : https://prove2.me/submissions/0a41df19-60ca-4100-a400-bc12fba6f74b

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselConstantBoundsOfGeTwoNPowFiveStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_c5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitian
import Theorems.hex_18.hex_04.Thm_GlobalTheory_SgInf_BeForm_integrable_opn
import Theorems.hex_e9.hex_d3.Thm_GlobalTheory_SgInf_BeForm_coef_act_left
import Theorems.hex_5c.hex_71.Thm_GlobalTheory_SgInf_BeForm_ae_mem
import Theorems.hex_a5.hex_ef.Thm_GlobalTheory_SgInf_BeForm_aesm_bint
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup
import Theorems.hex_b7.hex_c8.Thm_GlobalTheory_T_besselModelUnitaryGroup_opNorm_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.BeForm
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
variable {S : Set (Mat k r)} {σ : Mat k r → (H →L[ℂ] H)} {P : Mat k r → (Wp →L[ℂ] Wp)}
  {μ : Measure (Mt k r)} {a : ℝ}
namespace GlobalTheory.SgInf.BeForm
theorem _root_.solution (hS : IsClosedSub k r S) (hσ : IsURepOn (GG k r) σ) (hPc : ContinuousOn P S)
    (hPb : ∀ s ∈ S, ‖P s‖ ≤ 1) (hμ : IsHaarOn S μ) (hint : normInt μ a < ⊤) (ha : 0 < a)
    {u u' : H} {C : ℝ} (hC : ∀ g ∈ GG k r, ‖coef σ u u' g‖ ≤ C * opn g ^ (-a)) :
    ContinuousOn (fun x => ∫ s, bint σ P (σ x u) u' s ∂μ) (GG k r) := by
  have hop := GlobalTheory.T.besselModelUnitaryGroup_opNorm_properties k r
  have hdet : IsUnit (Hpk k r).det := Matrix.isUnit_det_of_right_inverse (hpkFacts k r).2.1
  have : FirstCountableTopology (Mat k r) := inferInstanceAs (FirstCountableTopology (Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℂ))
  intro x0 hx0
  have hev : ∀ᶠ x in 𝓝[GG k r] x0, x ∈ GG k r ∧ opn x ≤ opn x0 + 1 := by
    have h1 : ∀ᶠ x in 𝓝 x0, opn x < opn x0 + 1 :=
      hop.2.2.1.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with x hx hx'
    exact ⟨hx, hx'.le⟩
  refine continuousWithinAt_of_dominated
    (bound := fun s : Mt k r => |C| * (opn x0 + 1) ^ a * opn (Matrix.of s : Mat k r) ^ (-a)) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with x hx
    exact GlobalTheory.SgInf.BeForm.aesm_bint hS hσ hPc hμ (σ x u) u'
  · filter_upwards [hev] with x hx
    filter_upwards [GlobalTheory.SgInf.BeForm.ae_mem hμ] with s hs
    have hsG : (Matrix.of s : Mat k r) ∈ GG k r := hS.1 hs
    have hsi : (Matrix.of s : Mat k r)⁻¹ ∈ S := hS.2.2.2.2 _ hs
    have hxG : x ∈ GG k r := hx.1
    have hsxG : (Matrix.of s : Mat k r) * x ∈ GG k r := (uHGroup _ (Hpk k r) hdet).2.1 _ hsG _ hxG
    have hp : 1 ≤ opn (Matrix.of s : Mat k r) := (hop.1 _ hsG).2
    have hq : 1 ≤ opn x := (hop.1 _ hxG).2
    have hw1 : 1 ≤ opn ((Matrix.of s : Mat k r) * x) := (hop.1 _ hsxG).2
    have hw : opn (Matrix.of s : Mat k r) / opn x ≤ opn ((Matrix.of s : Mat k r) * x) :=
      (hop.2.2.2.2.2.2.1 _ hsG _ hxG).1
    have hpq : 0 < opn (Matrix.of s : Mat k r) / opn x := div_pos (by linarith) (by linarith)
    have key : opn ((Matrix.of s : Mat k r) * x) ^ (-a) ≤
        (opn x0 + 1) ^ a * opn (Matrix.of s : Mat k r) ^ (-a) := by
      calc opn ((Matrix.of s : Mat k r) * x) ^ (-a) ≤ (opn (Matrix.of s : Mat k r) / opn x) ^ (-a) :=
            Real.rpow_le_rpow_of_nonpos hpq hw (by linarith)
        _ = opn x ^ a * opn (Matrix.of s : Mat k r) ^ (-a) := by
            rw [Real.div_rpow (by linarith) (by linarith), Real.rpow_neg (by linarith : (0:ℝ) ≤ opn x),
              div_inv_eq_mul, mul_comm]
        _ ≤ (opn x0 + 1) ^ a * opn (Matrix.of s : Mat k r) ^ (-a) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) hx.2 ha.le)
              (Real.rpow_nonneg (by linarith) _)
    have hc := hC _ hsxG
    have hPn := hPb _ hsi
    have hwpos : 0 ≤ opn ((Matrix.of s : Mat k r) * x) ^ (-a) := Real.rpow_nonneg (by linarith) _
    calc ‖bint σ P (σ x u) u' s‖
        = ‖coef σ (σ x u) u' (Matrix.of s)‖ * ‖P (Matrix.of s : Mat k r)⁻¹‖ := by rw [bint, norm_smul]
      _ ≤ ‖coef σ (σ x u) u' (Matrix.of s)‖ * 1 := by gcongr
      _ = ‖coef σ u u' ((Matrix.of s : Mat k r) * x)‖ := by
          rw [mul_one, GlobalTheory.SgInf.BeForm.coef_act_left hσ hsG hxG]
      _ ≤ C * opn ((Matrix.of s : Mat k r) * x) ^ (-a) := hc
      _ ≤ |C| * opn ((Matrix.of s : Mat k r) * x) ^ (-a) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hwpos
      _ ≤ |C| * ((opn x0 + 1) ^ a * opn (Matrix.of s : Mat k r) ^ (-a)) :=
          mul_le_mul_of_nonneg_left key (abs_nonneg C)
      _ = |C| * (opn x0 + 1) ^ a * opn (Matrix.of s : Mat k r) ^ (-a) := by ring
  · exact (GlobalTheory.SgInf.BeForm.integrable_opn hint).const_mul _
  · refine Filter.Eventually.of_forall (fun s => ?_)
    show ContinuousWithinAt
      (fun x => ⟪u', σ (Matrix.of s : Mat k r) (σ x u)⟫_ℂ • P (Matrix.of s : Mat k r)⁻¹) (GG k r) x0
    exact (ContinuousWithinAt.inner (𝕜 := ℂ) continuousWithinAt_const
      ((σ (Matrix.of s : Mat k r)).continuous.continuousAt.comp_continuousWithinAt ((hσ.2.2 u) x0 hx0))).smul
      continuousWithinAt_const
end GlobalTheory.SgInf.BeForm
