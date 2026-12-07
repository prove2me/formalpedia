-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C6.parabolic_conj_weyl_crossing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:20.935603+00:00
-- url     : https://prove2.me/submissions/67d0bfd7-020a-4853-ace3-468785abfac4

import Definitions.hex_7a.hex_9b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_GeometricRayBounds
import Definitions.hex_c5.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_PaddedMatrixIdentity_Conjpar
import Theorems.hex_b1.hex_9c.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_padded_matrix_mul_submatrix
import Theorems.hex_67.hex_26.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_mul_padded_matrix_submatrix
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_5d.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C6_cM_rat__ee67f1662438
import Theorems.hex_bf.hex_53.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C6_fix_cM__efea4e331a8a
import Theorems.hex_c8.hex_91.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_inFrame_j
import Theorems.hex_82.hex_2c.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_j_par
import Theorems.hex_50.hex_80.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_j_rat
import Theorems.hex_21.hex_6c.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_emS_cM
import Theorems.hex_29.hex_64.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_fix_inv
import Theorems.hex_a5.hex_24.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_fix_j
import Theorems.hex_25.hex_80.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_fix_mul
import Theorems.hex_e3.hex_21.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_stab_dec
import Theorems.hex_c8.hex_12.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_w1_mul_j_comm
import Theorems.hex_d1.hex_cc.Thm_PositivityTheory_SiegelWeilFormula_kfour_inFrame_injective
import Theorems.hex_24.hex_d3.Thm_PositivityTheory_SiegelWeilFormula_kunf_inFrame_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory.SiegelWeilFormula.Act.C4
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
namespace PositivityTheory.SiegelWeilFormula.Act.C6
theorem _root_.solution (h : Hyp L nb uM nb' w₁ cM δ) {p' : G2 σ L.Y} (hp : p' ∈ par2 σ L.Y) (hpr : p' ∈ rat2 σ L.Y) (c : Cr L) :
    ∃ p ∈ par2 σ d.Y, p ∈ rat2 σ d.Y ∧ ∃ c₂ : Cr L, w₁ * (cM c.1 * L.j p') = p * (w₁ * cM c₂.1) := by
  have hx : (L.j p')⁻¹ * cM c.1 * L.j p' ∈ rat2 σ d.Y :=
    mul_mem (mul_mem (inv_mem (j_rat L hpr)) (cM_rat' h c.2.1 c.2.2)) (j_rat L hpr)
  have hf : Fix L ((L.j p')⁻¹ * cM c.1 * L.j p') :=
    fix_mul (fix_mul (fix_inv (fix_j p')) (fix_cM' h c.1)) (fix_j p')
  obtain ⟨s, c₂, γ', hs, hsP, -, hγ', hx'⟩ := stab_dec h hx hf
  have hsub : (inFrame d.b ((L.j p')⁻¹ * cM c.1 * L.j p')).submatrix (emS L) (emS L) = 1 := by
    rw [GlobalTheory.EisBL.DoubledParabolic.inFrame_mul, GlobalTheory.EisBL.DoubledParabolic.inFrame_mul, ← map_inv, inFrame_j, inFrame_j,
      mul_padded_matrix_submatrix, padded_matrix_mul_submatrix, emS_cM h, Matrix.mul_one, ← GlobalTheory.EisBL.DoubledParabolic.inFrame_mul, inv_mul_cancel,
      GlobalTheory.EisBL.DoubledParabolic.inFrame_one]
  have hγ1 : γ' = 1 := kunf.inFrame_injective L.b (by rw [hγ', hsub, GlobalTheory.EisBL.DoubledParabolic.inFrame_one])
  rw [hγ1, map_one, mul_one] at hx'
  refine ⟨L.j p' * (w₁ * s * w₁⁻¹), mul_mem (j_par L hp) hsP,
    mul_mem (j_rat L hpr) (mul_mem (mul_mem h.wr hs) (inv_mem h.wr)), c₂, ?_⟩
  have hw := w1_mul_j_comm h p'
  calc w₁ * (cM c.1 * L.j p') = w₁ * L.j p' * ((L.j p')⁻¹ * cM c.1 * L.j p') := by group
    _ = L.j p' * w₁ * (s * cM c₂.1) := by rw [hw, hx']
    _ = L.j p' * (w₁ * s * w₁⁻¹) * (w₁ * cM c₂.1) := by group
end PositivityTheory.SiegelWeilFormula.Act.C6
