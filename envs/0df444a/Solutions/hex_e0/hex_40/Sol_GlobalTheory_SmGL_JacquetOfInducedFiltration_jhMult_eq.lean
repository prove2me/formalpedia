-- Prove2me | solution 1 for GlobalTheory.SmGL.JacquetOfInducedFiltration.jhMult_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:44:47.88812+00:00
-- url     : https://prove2.me/submissions/9ed2193a-f2ae-4cbe-8302-ee492818ac71

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_8e.hex_c7.Thm_GlobalTheory_SmGL_jhMult_filtration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory
open GlobalTheory.SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α β n : Type} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β] [Fintype n]
  [DecidableEq n] {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
namespace GlobalTheory.SmGL
namespace JacquetOfInducedFiltration
theorem _root_.solution (h : JacquetOfInducedFiltration k)
    [Fintype (SizeMatrix m m')] (e : (Σ i, m i) ≃ n) (e' : (Σ j, m' j) ≃ n)
    {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Levi k m) W} (hρ : IsSmooth ρ)
    (f : ∀ (b : SizeMatrix m m') i, (Σ j, Fin (b.1 i j)) ≃ m i)
    (g : ∀ (b : SizeMatrix m m') j, (Σ i, Fin (b.1 i j)) ≃ m' j)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ (Levi k m') Y}
    (hτ : τ.IsIrreducible) :
    jhMult τ (jac e' (parInd e ρ)) = ∑ b, jhMult τ (cellFunctor (f b) (g b) ρ) := by
  obtain ⟨N, b, hb⟩ := h α β n m m' e e'
  obtain ⟨S, h1, h2, h3, h4⟩ := hb W ρ hρ
  exact (jhMult_filtration hτ S h1 h2 h3).trans (Fintype.sum_equiv b _ _ fun t =>
    (h4 t (f (b t)) (g (b t))).elim fun φ => jhMult_congr_right τ φ)
end JacquetOfInducedFiltration
end GlobalTheory.SmGL
