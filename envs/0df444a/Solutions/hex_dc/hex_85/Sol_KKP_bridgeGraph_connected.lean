-- Prove2me | solution 1 for KKP.bridgeGraph_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:18.626162+00:00
-- url     : https://prove2.me/submissions/d44b1580-7c34-43ca-a5e4-3c29aa8285ab

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge

set_option autoImplicit true
@[expose] public section
public section
open KKP
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) : (bridgeGraph s).Connected := by
  let a : Fin s := ⟨0, hs⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable (bridgeGraph s)).mpr
  refine ⟨.inr 0, ?_⟩
  intro w
  cases w with
  | inr b =>
    by_cases hb : b = 0
    · subst b; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by simpa [bridgeGraph, bridgeAdj] using Ne.symm hb)
  | inl p =>
    rcases p with ⟨i, b⟩
    have hbridge : (bridgeGraph s).Reachable (.inr 0) (.inl (0, a)) :=
      SimpleGraph.Adj.reachable (by simp [bridgeGraph, bridgeAdj, a])
    by_cases hi : i = 0
    · subst i
      have h₁ : (bridgeGraph s).Adj (.inl (0, a)) (.inl (1, a)) := by
        simp [bridgeGraph, bridgeAdj]
      have h₂ : (bridgeGraph s).Adj (.inl (1, a)) (.inl (0, b)) := by
        simp [bridgeGraph, bridgeAdj]
      exact hbridge.trans (h₁.reachable.trans h₂.reachable)
    · exact hbridge.trans (SimpleGraph.Adj.reachable
        (by simpa [bridgeGraph, bridgeAdj] using Ne.symm hi))
end KKP
