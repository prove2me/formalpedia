-- Prove2me | solution 1 for BorsukRetracts.borsuk_homotopy_extension
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T02:44:37.679535+00:00
-- url     : https://prove2.me/submissions/4fd4d3ea-87da-46ad-9002-1e2502912946

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Homotopy.Basic
import Mathlib

universe u v

open BorsukRetracts

theorem solution
    {X : Type u} [TopologicalSpace X] (hX : ClassMetrizable X)
    {Y : Type v} [TopologicalSpace Y] (hY : IsANE ClassMetrizable.{u} Y)
    {A : Set X} (hA : IsClosed A)
    (f₀ : C(X, Y))
    (H : C(A × Set.Icc (0 : ℝ) 1, Y))
    (hH₀ : ∀ a : A, H (a, ⟨0, by norm_num⟩) = f₀ a) :
    ∃ H' : C(X × Set.Icc (0 : ℝ) 1, Y),
      (∀ x : X, H' (x, ⟨0, by norm_num⟩) = f₀ x) ∧
      (∀ (a : A) (t : Set.Icc (0 : ℝ) 1), H' (a.1, t) = H (a, t)) := by
  classical
  obtain ⟨hXm, hXt⟩ := hX
  letI : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  -- the glued map on the whole product
  let g : X × Set.Icc (0 : ℝ) 1 → Y := fun p => if h : p.1 ∈ A then H (⟨p.1, h⟩, p.2) else f₀ p.1
  let B₀ : Set (X × Set.Icc (0 : ℝ) 1) := {p | p.2 = z}
  let B₁ : Set (X × Set.Icc (0 : ℝ) 1) := {p | p.1 ∈ A}
  let B : Set (X × Set.Icc (0 : ℝ) 1) := B₀ ∪ B₁
  have hB₀ : IsClosed B₀ := isClosed_eq continuous_snd continuous_const
  have hB₁ : IsClosed B₁ := hA.preimage continuous_fst
  have hB : IsClosed B := hB₀.union hB₁
  have hg : ContinuousOn g B := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hB₀ hB₁
    · refine (f₀.continuous.comp continuous_fst).continuousOn.congr ?_
      intro p hp
      have hp' : p.2 = z := hp
      by_cases h : p.1 ∈ A
      · simp only [g, h, dite_true, Function.comp_apply]
        rw [hp']
        exact hH₀ ⟨p.1, h⟩
      · simp only [g, h, dite_false, Function.comp_apply]
    · rw [continuousOn_iff_continuous_domRestrict]
      have : B₁.domRestrict g = fun q : B₁ => H (⟨q.1.1, q.2⟩, q.1.2) := by
        funext q
        show g q.1 = _
        simp only [g, dif_pos (show q.1.1 ∈ A from q.2)]
      rw [this]
      exact H.continuous.comp
        (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val))
  have hProd : ClassMetrizable (X × Set.Icc (0 : ℝ) 1) := ⟨inferInstance, inferInstance⟩
  obtain ⟨U, hUo, hBU, G, hG⟩ :=
    hY (X × Set.Icc (0 : ℝ) 1) hProd B hB ⟨fun p => g p.1, hg.domRestrict⟩
  -- tube lemma
  let V : Set X := {x | ∀ t : Set.Icc (0 : ℝ) 1, (x, t) ∈ U}
  have hVo : IsOpen V := by
    have hc : IsClosed (Prod.fst '' Uᶜ) := isClosedMap_fst_of_compactSpace _ hUo.isClosed_compl
    convert hc.isOpen_compl using 1
    ext x
    simp [V]
  have hAV : A ⊆ V := by
    intro x hx t
    exact hBU (Or.inr hx)
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed hVo.isClosed_compl hA
    (Set.disjoint_compl_left_iff_subset.mpr hAV)
  have hsI : ∀ p : X × Set.Icc (0 : ℝ) 1, p.2.1 * φ p.1 ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    obtain ⟨h0, h1⟩ := hφI p.1
    obtain ⟨t0, t1⟩ := p.2.2
    exact ⟨mul_nonneg t0 h0, by nlinarith⟩
  let s : X × Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun p => ⟨p.2.1 * φ p.1, hsI p⟩
  have hs : Continuous s := by
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).mul
      (φ.continuous.comp continuous_fst)) _
  have hmem : ∀ p : X × Set.Icc (0 : ℝ) 1, (p.1, s p) ∈ U := by
    intro p
    by_cases hp : p.1 ∈ V
    · exact hp _
    · apply hBU
      left
      show s p = z
      apply Subtype.ext
      simp [s, z, hφ0 hp]
  let k : C(X × Set.Icc (0 : ℝ) 1, U) :=
    ⟨fun p => ⟨(p.1, s p), hmem p⟩, (continuous_fst.prodMk hs).subtype_mk _⟩
  refine ⟨G.comp k, ?_, ?_⟩
  · intro x
    have hxB : ((x, z) : X × Set.Icc (0 : ℝ) 1) ∈ B := Or.inl rfl
    have e : k (x, z) = ⟨(x, z), hBU hxB⟩ :=
      Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [k, s, z])))
    change G (k (x, z)) = f₀ x
    rw [e]
    rw [hG ⟨(x, z), hxB⟩]
    show g (x, z) = f₀ x
    by_cases hx : x ∈ A
    · simp only [g, hx, dite_true]
      exact hH₀ ⟨x, hx⟩
    · simp only [g, hx, dite_false]
  · intro a t
    have haB : ((a.1, t) : X × Set.Icc (0 : ℝ) 1) ∈ B := Or.inr a.2
    have e : k (a.1, t) = ⟨(a.1, t), hBU haB⟩ :=
      Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [k, s, hφ1 a.2])))
    change G (k (a.1, t)) = H (a, t)
    rw [e]
    rw [hG ⟨(a.1, t), haB⟩]
    show g (a.1, t) = H (a, t)
    simp only [g, a.2, dite_true]
