-- Prove2me | solution 1 for ConstTimeSurgeryHGP.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:27:32.0127+00:00
-- url     : https://prove2.me/submissions/f622b258-424f-4b0c-b84d-725c50165cdf

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

open ConstTimeSurgeryHGP

namespace Prop3Aux

open BasedComplex

/-- In a three-term complex with `H₋₁ = 0`, a degree `-1` cochain with zero coboundary vanishes:
each degree `-1` basis cell is a boundary, and coboundaries pair to zero with boundaries. -/
lemma cochain_eq_zero {G : BasedComplex} (hG : IsThreeTerm G) (hH : G.HomologyVanishes (-1))
    (a : G.Cell → ZMod 2) (ha : ∀ u, a u ≠ 0 → G.deg u = -1) (hδ : G.bd.transpose.mulVec a = 0) :
    a = 0 := by
  classical
  funext u
  by_contra hne
  have hu : G.deg u = -1 := ha u hne
  -- the basis vector `e_u` is a `(-1)`-cycle
  set e : G.Cell → ZMod 2 := fun v => if v = u then 1 else 0 with hedef
  have hechain : G.IsChain (-1) e := by
    intro v hv
    by_cases h : v = u
    · rw [h]; exact hu
    · simp [hedef, h] at hv
  have hecyc : G.bd.mulVec e = 0 := by
    funext v
    simp only [Matrix.mulVec, dotProduct, hedef, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply]
    by_contra hb
    have h1 := G.bd_deg v u hb
    have h2 := hG v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    omega
  obtain ⟨z, -, hz⟩ := hH e ⟨hechain, hecyc⟩
  -- pair `a` with `e = ∂ z`
  have hpair : e ⬝ᵥ a = z ⬝ᵥ (G.bd.transpose.mulVec a) := by
    rw [hz, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [hδ, dotProduct_zero] at hpair
  have : e ⬝ᵥ a = a u := by
    simp [hedef, dotProduct]
  rw [this] at hpair
  exact hne hpair

lemma wt_inr_le {α β : Type} [Fintype α] [Fintype β] (x : α ⊕ β → ZMod 2) :
    wt (fun q => x (Sum.inr q)) ≤ wt x := by
  unfold wt
  apply Finset.card_le_card_of_injOn Sum.inr
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter] at hq
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hq.2⟩
  · intro q₁ _ q₂ _ h
    exact Sum.inr_injective h

end Prop3Aux

open Prop3Aux in
/-- Proposition 3 (arXiv:2603.02157v1, p. 13): for any finite family of three-term gadgets
`g[i] : G[i]• → C•` into a classical two-term complex satisfying gadget condition 2, and every
natural `d ≤ d^0(C•)`, the compacted 1D cone has `d^0(cone(ḡ)) ≥ d`. -/
theorem solution {C : BasedComplex} (hC : IsTwoTerm C) {t : ℕ}
    {G : Fin t → BasedComplex} (g : ∀ i, ChainMap (G i) C) (hG : ∀ i, IsThreeTerm (G i))
    (h2 : ∀ i, GadgetCond2 (G i)) (d : ℕ) (hd : (d : ℕ∞) ≤ C.cosysDist 0) :
    (d : ℕ∞) ≤ (cone (sumMap g)).cosysDist 0 := by
  unfold BasedComplex.cosysDist
  apply le_iInf₂
  rintro x ⟨hcoc, hncob⟩
  set a : (sigmaComplex G).Cell → ZMod 2 := fun p => x (Sum.inl p) with hadef
  set c : C.Cell → ZMod 2 := fun q => x (Sum.inr q) with hcdef
  have hx : x = Sum.elim a c := by
    funext p; cases p <;> rfl
  -- the two components of the coboundary
  have hδ : (Matrix.fromBlocks (sigmaComplex G).bd 0 (sumMap g).mat C.bd).transpose.mulVec
      (Sum.elim a c) = 0 := by
    have h := hcoc.2
    rw [hx] at h
    exact h
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec] at hδ
  have hδA : (sigmaComplex G).bd.transpose.mulVec a + (sumMap g).mat.transpose.mulVec c = 0 := by
    have := congrFun hδ
    funext p
    have hp := this (Sum.inl p)
    simpa using hp
  have hδC : C.bd.transpose.mulVec c = 0 := by
    have := congrFun hδ
    funext q
    have hq := this (Sum.inr q)
    simpa using hq
  -- degrees of the components
  have hachain : ∀ p, a p ≠ 0 → (sigmaComplex G).deg p = -1 := by
    intro p hp
    have := hcoc.1 (Sum.inl p) hp
    change (sigmaComplex G).deg p + 1 = 0 at this
    omega
  have hcchain : C.IsChain 0 c := by
    intro q hq
    exact hcoc.1 (Sum.inr q) hq
  by_cases hc0 : c = 0
  · -- then `a` is a cocycle of the gadgets, hence zero, and `x = 0` is a coboundary
    exfalso
    rw [hc0, Matrix.mulVec_zero, add_zero] at hδA
    have ha0 : a = 0 := by
      funext ⟨i, u⟩
      set ai : (G i).Cell → ZMod 2 := fun v => a ⟨i, v⟩ with haidef
      have hai : ai = 0 := by
        apply cochain_eq_zero (hG i) (h2 i).2 ai
        · intro v hv
          exact hachain ⟨i, v⟩ hv
        · funext v
          have h := congrFun hδA ⟨i, v⟩
          have h' : ((sigmaComplex G).bd.transpose.mulVec a) ⟨i, v⟩ = 0 := h
          have key : ((G i).bd.transpose.mulVec ai) v =
              ((sigmaComplex G).bd.transpose.mulVec a) ⟨i, v⟩ := by
            show ∑ w, ((G i).bd.transpose) v w * ai w =
              ∑ p : (Σ k, (G k).Cell),
                (Matrix.blockDiagonal' fun k => (G k).bd).transpose ⟨i, v⟩ p * a p
            rw [Matrix.blockDiagonal'_transpose, Fintype.sum_sigma, Finset.sum_eq_single i]
            · refine Finset.sum_congr rfl (fun w _ => ?_)
              rw [Matrix.blockDiagonal'_apply_eq]
            · intro j _ hj
              refine Finset.sum_eq_zero (fun w _ => ?_)
              rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), zero_mul]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [key, h']
          rfl
      exact congrFun hai u
    apply hncob
    refine ⟨0, fun _ h => absurd rfl h, ?_⟩
    rw [Matrix.mulVec_zero, hx, ha0, hc0]
    funext p; cases p <;> rfl
  · -- `c` is a nontrivial `0`-cocycle of `C`
    have hcocC : C.IsCocycle 0 c := ⟨hcchain, hδC⟩
    have hncobC : ¬ C.IsCoboundary 0 c := by
      rintro ⟨y, hy, hcy⟩
      apply hc0
      have hy0 : y = 0 := by
        funext q
        by_contra hq
        have h1 := hy q hq
        have h2' := hC q
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2'
        omega
      rw [hcy, hy0, Matrix.mulVec_zero]
    have hle1 : C.cosysDist 0 ≤ (wt c : ℕ∞) := by
      unfold BasedComplex.cosysDist
      exact iInf₂_le c ⟨hcocC, hncobC⟩
    have hle2 : wt c ≤ wt x := wt_inr_le x
    calc (d : ℕ∞) ≤ C.cosysDist 0 := hd
      _ ≤ (wt c : ℕ∞) := hle1
      _ ≤ (wt x : ℕ∞) := by exact_mod_cast hle2
