-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.redCell_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:42:29.795962+00:00
-- url     : https://prove2.me/submissions/2f8efdeb-30ee-4c7e-b96c-0599213101bb

import Definitions.hex_c9.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_AdmissibleLeHolds
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_ca.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ContinuousPA
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7c.hex_9f.Thm_PositivityTheory_Rg_BcB_E1_img_top
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB.D1
open GroundTheory.Automorphic.Reduction
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
namespace PositivityTheory.Rg.BcB.E1
theorem _root_.solution (h1 : SizeBasic) (h2 : DegBdd) (h3 : DegRat) (h4 : DegRight) (h5 : TorNorm) (h6 : CutBox)
    (h7 : RedBasic) : RedCell := by
  intro E _ _ _ n Ω₀ hΩ
  obtain ⟨s1, s2, -, c, s4⟩ := h1 E n
  obtain ⟨r, hr⟩ := s1 Ω₀ hΩ
  obtain ⟨s, hs⟩ := (h2 E n).1 1
  obtain ⟨C, hC0, hC⟩ := h4 E n
  obtain ⟨C₁, hC₁0, hC₁⟩ := h6 E n Ω₀ hΩ
  set t : ℝ := |s| + |deg (1 : GA E n) ⊤| with ht
  have ht0 : 0 ≤ t := by positivity
  set d : ℝ := (Module.finrank ℚ E : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set C₂ : ℝ := 1 + C₁ * (1 + t + C) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨C₂ + (2 * d + |r| + |c|), by positivity, fun x o ho => ⟨?_, ?_⟩⟩
  · have key : ∀ γ, ‖x‖ / C₂ - 1 ≤ logSize (ratGL E n γ * (An.tor E x * o)) := fun γ => by
      set h : GA E n := ratGL E n γ * (An.tor E x * o) with hh
      have h0 := s2 h
      have a := hC₁ x o ho (t + C * (1 + logSize h)) (by positivity) (fun W _ => by
        have b1 := hC 1 h (img γ W)
        rw [one_mul, hh, h3, ← hh] at b1
        have b2 := hs ⟨img γ W, rfl⟩
        linarith [le_abs_self s, abs_nonneg (deg (1 : GA E n) ⊤)]) (by
        have b1 := hC h h⁻¹ ⊤
        have b2 : logSize h⁻¹ = logSize h := by rw [logSize, logSize, inv_inv, add_comm]
        have b3 : deg h ⊤ = deg (An.tor E x * o : GA E n) ⊤ := by rw [← h3 E n (An.tor E x * o) γ ⊤, img_top]
        rw [mul_inv_cancel, b2, b3] at b1
        linarith [neg_abs_le (deg (1 : GA E n) ⊤), abs_nonneg s])
      rw [sub_le_iff_le_add, div_le_iff₀ hC₂0]
      have : 0 ≤ C₁ * (1 + t) * logSize h := by positivity
      nlinarith
    have a : ‖x‖ / C₂ - 1 ≤ red (An.tor E x * o : GA E n) := le_ciInf key
    rw [sub_le_iff_le_add, div_le_iff₀ hC₂0] at a
    have a0 := ((h7 E n).2.1 (An.tor E x * o)).1
    have : 0 ≤ (2 * d + |r| + |c|) * (1 + red (An.tor E x * o : GA E n)) := by positivity
    nlinarith
  · have a1 := ((h7 E n).2.1 (An.tor E x * o)).2
    have a2 := s4 (An.tor E x) o
    have a3 := ((h5 E).2 n x).2
    have a4 := hr o ho
    have : 0 ≤ (C₂ + |r| + |c|) * ‖x‖ := by positivity
    nlinarith [le_abs_self r, le_abs_self c]
end PositivityTheory.Rg.BcB.E1
