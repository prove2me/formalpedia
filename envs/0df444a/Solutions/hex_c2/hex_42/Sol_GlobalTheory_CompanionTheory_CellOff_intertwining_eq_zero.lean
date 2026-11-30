-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellOff.intertwining_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:56:24.214258+00:00
-- url     : https://prove2.me/submissions/4dd937fa-de8c-4c57-b87e-5733572221a0

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix GlobalTheory.CellScalarTwo
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellOff
namespace GlobalTheory.CompanionTheory.CellOff
theorem _root_.solution {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (φ : ρ.IntertwiningMap σ) (x : G) (l m : ℂ) (h₁ : ∀ v, ρ x v = l • v) (h₂ : ∀ w, σ x w = m • w)
    (hne : l ≠ m) : φ.toLinearMap = 0 := by
  ext v
  have h := φ.isIntertwining ρ σ x v
  rw [h₁, h₂, map_smul] at h
  have h3 : (l - m) • φ.toLinearMap v = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.2 h
  rw [LinearMap.zero_apply]
  exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
end GlobalTheory.CompanionTheory.CellOff
