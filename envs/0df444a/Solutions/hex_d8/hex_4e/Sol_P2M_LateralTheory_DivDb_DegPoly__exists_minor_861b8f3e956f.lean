-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_DegPoly__exists_minor_861b8f3e956f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:51:03.29372+00:00
-- url     : https://prove2.me/submissions/6aef0e3a-76ee-480f-9722-4b70d2cc94ef

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegPoly₂
namespace LateralTheory.DivDb.DegPoly₂
theorem _root_.solution {F ι : Type*} [Field F] [Fintype ι] {k : ℕ} (v : Fin k → ι → F)
    (hv : LinearIndependent F v) :
    ∃ l : Fin k → ι, (Matrix.of fun a b => v b (l a)).det ≠ 0 := by
  classical
  let r : ι → Fin k → F := fun i b => v b i
  let V : Matrix ι (Fin k) F := Matrix.of r
  have h1 : V.rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have : V.col = v := by funext b i; rfl
    rw [this, finrank_span_eq_card hv, Fintype.card_fin]
  have h2 : Submodule.span F (Set.range r) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Matrix.rank_eq_finrank_span_row V
    rw [h1] at this
    rw [Module.finrank_fin_fun]
    exact this.symm
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' F r
  rw [h2] at hsp
  let bs := Module.Basis.mk hli (by rw [hsp])
  have : Finite κ := Module.Finite.finite_basis bs
  haveI : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card κ = k := by
    rw [← Module.finrank_eq_card_basis bs, Module.finrank_fin_fun]
  let e : Fin k ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨a ∘ e, ?_⟩
  have hrows : LinearIndependent F (Matrix.of fun a' b => v b ((a ∘ e) a')).row :=
    hli.comp e e.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hrows
  exact hrows.ne_zero
end LateralTheory.DivDb.DegPoly₂
