-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.SplitFrob.frob_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:16:14.417209+00:00
-- url     : https://prove2.me/submissions/71dd1e69-f701-45bc-82ec-99c7bfef2f09

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_8e.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedTwoCharactersNotScalar
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitFrob
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {e : (Σ a, m a) ≃ n} {ρ : Representation ℂ (Levi k m) X}
theorem solution {S S' : Subrepresentation (parInd e ρ)} (h : IsCompl S S') (v : IndSp e ρ) :
    (frob h).toLinearMap (Submodule.Quotient.mk v) = lam h v := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold frob; try unfold toLinearMap; try unfold Submodule.Quotient.mk; first | rfl | ring | abel | norm_num | simp_all | grind)
