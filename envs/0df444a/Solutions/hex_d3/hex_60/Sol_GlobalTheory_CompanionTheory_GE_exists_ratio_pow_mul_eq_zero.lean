-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.exists_ratio_pow_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:47:43.378264+00:00
-- url     : https://prove2.me/submissions/c6cbab7c-0244-40b9-b39d-b6e5d438e6b5

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_7a.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPow
import Theorems.hex_f6.hex_e3.Thm_GlobalTheory_CompanionTheory_GE_app_presheaf_map
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_61.hex_bb.Thm_GlobalTheory_ProjSpace_resG_formOn
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace resG)
open GlobalTheory.ProjSpace (chart formOn ratioOn ratio)
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution {Y : Scheme.{0}} (φ : Y ⟶ PSpace R N) [QuasiCompact φ] (n : ℕ)
    (f : MvPolynomial (Fin (N + 1)) R) (hf : f.IsHomogeneous n) (k : Fin (N + 1))
    (h0 : (φ.app (chart R N k)).hom (formOn (chart R N k) k le_rfl n f hf) = 0)
    (j : Fin (N + 1)) :
    ∃ m : ℕ, (φ.app (chart R N j)).hom (ratio R N j k) ^ m *
      (φ.app (chart R N j)).hom (formOn (chart R N j) j le_rfl n f hf) = 0 := by
  have hW : φ ⁻¹ᵁ (chart R N j ⊓ chart R N k) ≤ φ ⁻¹ᵁ chart R N j :=
    (TopologicalSpace.Opens.map φ.base).monotone inf_le_left
  have hW' : φ ⁻¹ᵁ (chart R N j ⊓ chart R N k) ≤ φ ⁻¹ᵁ chart R N k :=
    (TopologicalSpace.Opens.map φ.base).monotone inf_le_right
  have e1 := GlobalTheory.ProjSpace.resG_formOn (U := chart R N j) (i := j) (hi := le_rfl)
    (inf_le_left : chart R N j ⊓ chart R N k ≤ chart R N j) hf
  have e2 := GlobalTheory.ProjSpace.resG_formOn (U := chart R N k) (i := k) (hi := le_rfl)
    (inf_le_right : chart R N j ⊓ chart R N k ≤ chart R N k) hf
  have e3 := GlobalTheory.ProjSpace.formOn_eq_ratioOn_pow_mul (U := chart R N j ⊓ chart R N k) (i := j)
    (hi := inf_le_left) (j := k) inf_le_right hf
  have key : (Y.presheaf.map (homOfLE hW).op).hom
      ((φ.app (chart R N j)).hom (formOn (chart R N j) j le_rfl n f hf)) = 0 := by
    rw [← app_presheaf_map φ inf_le_left hW]
    erw [e1]
    rw [e3, ← e2, map_mul]
    erw [app_presheaf_map φ inf_le_right hW']
    rw [h0, map_zero, mul_zero]
  have hle : Y.basicOpen ((φ.app (chart R N j)).hom (ratio R N j k)) ≤ φ ⁻¹ᵁ (chart R N j ⊓ chart R N k) := by
    rw [← Scheme.preimage_basicOpen, GlobalTheory.ProjSpace.basicOpen_ratioOn]
  refine exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Y (U := φ ⁻¹ᵁ chart R N j)
    (φ.isCompact_preimage (GlobalTheory.ProjSpace.isAffineOpen_chart R N j).isCompact) _ _ ?_
  show (Y.presheaf.map (homOfLE _).op).hom _ = 0
  rw [show (homOfLE (Y.basicOpen_le _) : Y.basicOpen ((φ.app (chart R N j)).hom (ratio R N j k)) ⟶ φ ⁻¹ᵁ chart R N j) =
      homOfLE hle ≫ homOfLE hW from rfl, op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply, key,
    map_zero]
end GlobalTheory.CompanionTheory.GE
