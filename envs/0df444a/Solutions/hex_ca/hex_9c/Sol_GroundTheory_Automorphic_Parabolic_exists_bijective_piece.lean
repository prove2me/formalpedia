-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_bijective_piece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:05.930128+00:00
-- url     : https://prove2.me/submissions/73afee94-5ace-491d-ab61-e8c4d021e1b8

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Theorems.hex_c8.hex_a9.Thm_GroundTheory_Automorphic_Parabolic_pieceEval_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_ff.hex_e7.Thm_GroundTheory_Automorphic_Parabolic_levJacquetAction_mk
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
open MeasureTheory Measure
variable {w : Equiv.Perm (Fin n)}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {σ : Representation ℂ (levi F n β) W} (hσ : IsSmooth σ)
    (w : Equiv.Perm (Fin n)) (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) :
    ∃ e : Representation.IntertwiningMap (indRep (cellLeviSub F β δ w) (normInducing σ δ w))
      (σ.comp (leviConj w h).toMulEquiv.toMonoidHom), Function.Bijective e := by
  refine ⟨pieceEval w σ h, fun f₁ f₂ he => ?_, fun v => ?_⟩
  · rw [pieceEval_apply, pieceEval_apply] at he
    exact Subtype.ext (funext fun g => by rw [piece_apply_eq σ h f₁ g, piece_apply_eq σ h f₂ g, he])
  ·
    let φ : levi F n δ → innerJacquetSpace β δ w σ := fun g => innerEquiv σ h (σ (leviConj w h g) v)
    have hφ : φ ∈ indSpace (cellLeviSub F β δ w) (normInducing σ δ w) := by
      refine ⟨fun b g => ?_, ?_⟩
      · simp only [φ]
        rw [normInducing_eq_levJacquetAction σ h, innerEquiv_apply, innerEquiv_apply,
          levJacquetAction_mk, leviInfIncl_cellInnerHom h, map_mul, map_mul, Module.End.mul_apply]
      · refine ⟨(stabilizerOf σ v).comap (leviConj w h).toMulEquiv.toMonoidHom, ?_,
          fun k hk g => ?_⟩
        · rw [Subgroup.coe_comap]
          exact (hσ v).preimage (leviConj w h).continuous
        · simp only [φ]
          rw [map_mul, map_mul, Module.End.mul_apply]
          rw [Subgroup.mem_comap, mem_stabilizerOf] at hk
          rw [show σ ((leviConj w h) k) v = v from hk]
    refine ⟨⟨φ, hφ⟩, ?_⟩
    rw [pieceEval_apply]
    show (innerEquiv σ h).symm (innerEquiv σ h (σ (leviConj w h 1) v)) = v
    rw [LinearEquiv.symm_apply_apply, map_one, map_one, Module.End.one_apply]
end GroundTheory.Automorphic.Parabolic
