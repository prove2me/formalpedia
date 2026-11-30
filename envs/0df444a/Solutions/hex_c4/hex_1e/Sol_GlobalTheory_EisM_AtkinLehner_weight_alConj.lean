-- Prove2me | solution 1 for GlobalTheory.EisM.AtkinLehner.weight_alConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:58:40.674143+00:00
-- url     : https://prove2.me/submissions/ed629177-7614-407a-a178-b79e413b819f

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_bb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionHeckeUEqSumSlash
import Definitions.hex_2d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeTOperatorQExpansionSlashSum
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetProperties
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterSlashSumIndepReps
import Definitions.hex_7f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftGamma0CosetDecompositionHeckeRepTOperator
import Definitions.hex_74.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeULeftRepresentativesLevelChange
import Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerIntertwinesHeckeOperators
import Theorems.hex_d2.hex_e2.Thm_GlobalTheory_EisM_AtkinLehner_alConj_00_N
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.AtkinLehner
variable {N l : ℕ} {a b c d : ℤ}
namespace GlobalTheory.EisM.AtkinLehner
theorem _root_.solution (χ : DirichletCharacter ℂ N) (h : (N : ℤ) * a * d - l * b * c = 1) (hN : 0 < N) (hl : 0 < l)
    (m : ℕ) (hm : m.Coprime N) (δ : M2) (hdet : δ.det = m) (hδ : ((N * l : ℕ) : ℤ) ∣ δ 1 0) :
    ch χ (δ 0 0) = ch χ m * ch χ⁻¹ (alConj N l a b c d δ 0 0) := by
  have hN10 : (N : ℤ) ∣ δ 1 0 := dvd_trans ⟨l, by push_cast; ring⟩ hδ
  have e1 : ((alConj N l a b c d δ 0 0 : ℤ) : ZMod N) = ((δ 1 1 : ℤ) : ZMod N) :=
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (alConj_00_N h hN hl δ)).symm
  have e2 : ((δ 0 0 : ℤ) : ZMod N) * ((δ 1 1 : ℤ) : ZMod N) = (m : ZMod N) := by
    have e3 : ((δ.det : ℤ) : ZMod N) = (m : ZMod N) := by rw [hdet]; simp
    rw [Matrix.det_fin_two] at e3
    push_cast at e3
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hN10, mul_zero, sub_zero] at e3
    exact e3
  have hu : IsUnit (m : ZMod N) := (ZMod.unitOfCoprime m hm).isUnit
  have hv : IsUnit ((δ 1 1 : ℤ) : ZMod N) := isUnit_of_mul_isUnit_right (e2 ▸ hu)
  have hχv : χ ((δ 1 1 : ℤ) : ZMod N) ≠ 0 := (hv.map χ).ne_zero
  simp only [ch]
  rw [e1, MulChar.inv_apply_eq_inv', Int.cast_natCast, ← e2, map_mul]
  field_simp
end GlobalTheory.EisM.AtkinLehner
