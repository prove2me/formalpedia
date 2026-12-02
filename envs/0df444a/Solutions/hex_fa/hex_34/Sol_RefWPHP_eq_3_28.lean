-- Prove2me | solution 1 for RefWPHP.eq_3_28
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:13:38.433645+00:00
-- url     : https://prove2.me/submissions/d4701942-0dab-4603-bdda-a7b07b2e58e3

import Mathlib
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_5a.hex_9f.Def_RefWPHP_LayeredRef
import Definitions.hex_5c.hex_29.Def_RefWPHP_sigma
import Definitions.hex_dd.hex_a6.Def_RefWPHP_phpCNF

section
set_option autoImplicit false

namespace RefWPHP.Dev.Basic

open PKFormula

theorem depth_or_le {V : Type} (l : List (PKFormula V)) (d : ℕ)
    (h : ∀ φ ∈ l, depth φ ≤ d) : depth (or l) ≤ d + 1 := by
  have : ∀ (l : List (PKFormula V)), (∀ φ ∈ l, depth φ ≤ d) →
      (l.map depth).foldr max 0 ≤ d := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (h a (by simp)) (ih fun φ hφ => h φ (by simp [hφ]))
  have h2 := this l h
  simp only [depth]
  simpa [List.attach_map_val] using Nat.succ_le_succ (this l h)

theorem isPK_snoc {V : Type} {d : ℕ} {Φ : Set (Cedent V)} {ρ : List (Cedent V)} {Γ : Cedent V}
    (h : IsPKDerivation d Φ ρ) (hs : PKStep Φ ρ Γ) (hd : ∀ φ ∈ Γ, depth φ ≤ d) :
    IsPKDerivation d Φ (ρ ++ [Γ]) := by
  intro i hi
  by_cases hlt : i < ρ.length
  · have := h i hlt
    rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact this
  · have hi' : i = ρ.length := by
      simp at hi; omega
    subst hi'
    simp
    exact ⟨hs, hd⟩

theorem isPK_nil {V : Type} (d : ℕ) (Φ : Set (Cedent V)) : IsPKDerivation d Φ [] := by
  intro i hi; simp at hi

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

theorem isPK_weak_last {V : Type} {d : ℕ} {Φ : Set (Cedent V)} {ρ : List (Cedent V)}
    {Γ Δ : Cedent V} (h : IsPKDerivation d Φ ρ) (hm : Γ ∈ ρ) (hs : Γ ⊆ Δ)
    (hd : ∀ φ ∈ Δ, depth φ ≤ d) :
    IsPKDerivationOf d Φ (ρ ++ [Δ]) Δ ∧ (ρ ++ [Δ]).length = ρ.length + 1 :=
  ⟨⟨isPK_snoc h (PKStep.weak Γ Δ hm hs) hd, by simp⟩, by simp⟩

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

end RefWPHP.Dev.Basic
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Size
open PKFormula RefWPHP.Dev.Basic

theorem size_or {V : Type} (l : List (PKFormula V)) : size (or l) = (l.map size).sum + 1 := by
  simp [size, List.attach_map_val]

def csize {V : Type} (Γ : Cedent V) : ℕ := (Γ.map size).sum

theorem derivSize_append {V : Type} (ρ E : List (Cedent V)) :
    derivSize (ρ ++ E) = derivSize ρ + derivSize E := by
  simp [derivSize]

theorem csize_append {V : Type} (Γ Δ : Cedent V) : csize (Γ ++ Δ) = csize Γ + csize Δ := by
  simp [csize]

theorem csize_cons {V : Type} (φ : PKFormula V) (Γ : Cedent V) :
    csize (φ :: Γ) = size φ + csize Γ := by simp [csize]

theorem csize_map_pos {V : Type} (vs : List V) : csize (vs.map (fun v => (pos v : PKFormula V))) = vs.length := by
  simp [csize, Function.comp_def, size]

theorem chain {V : Type} {Φ : Set (Cedent V)} {d : ℕ} (X : Cedent V)
    (hX : ∀ φ ∈ X, depth φ ≤ d) :
    ∀ (vs : List V) (ρ : List (Cedent V)), IsPKDerivation d Φ ρ →
      (X ++ vs.map (fun v => (pos v : PKFormula V))) ∈ ρ →
      (∀ v ∈ vs, ∃ T ∈ ρ, T ⊆ neg v :: X) →
      ∃ E : List (Cedent V), IsPKDerivation d Φ (ρ ++ E) ∧ X ∈ ρ ++ E ∧
        E.length ≤ 3 * vs.length ∧
        derivSize E ≤ vs.length * (3 * (2 + csize X + vs.length)) := by
  intro vs
  induction vs with
  | nil =>
    intro ρ hρ hm _
    refine ⟨[], by simpa using hρ, by simpa using hm, by simp, by simp [derivSize]⟩
  | cons v vs ih =>
    intro ρ hρ hm hT
    obtain ⟨T, hTρ, hTs⟩ := hT v (by simp)
    let Γ : Cedent V := X ++ vs.map (fun v => (pos v : PKFormula V))
    let L1 : Cedent V := pos v :: Γ
    let L2 : Cedent V := neg v :: Γ
    have hdΓ : ∀ φ ∈ Γ, depth φ ≤ d := by
      intro φ hφ; simp only [Γ, List.mem_append, List.mem_map] at hφ
      rcases hφ with h | ⟨a, _, rfl⟩
      · exact hX φ h
      · simp [depth]
    have h1 := isPK_snoc hρ (PKStep.weak _ L1 hm (by
      intro x hx; simp [L1, Γ] at hx ⊢; tauto)) (by
      intro φ hφ; simp only [L1, List.mem_cons] at hφ; rcases hφ with rfl | h
      · simp [depth]
      · exact hdΓ φ h)
    have h2 := isPK_snoc h1 (PKStep.weak T L2 (by simp [hTρ]) (by
      intro x hx; have := hTs hx; simp [L2, Γ] at this ⊢; tauto)) (by
      intro φ hφ; simp only [L2, List.mem_cons] at hφ; rcases hφ with rfl | h
      · simp [depth]
      · exact hdΓ φ h)
    have h3 := isPK_snoc h2 (PKStep.cut1 (pos v) Γ (by simp [L1]) (by simp [L2, dual])) hdΓ
    obtain ⟨E', hd', hX', hl', hs'⟩ := ih (ρ ++ [L1] ++ [L2] ++ [Γ]) h3 (by simp [hm, Γ]) (by
      intro w hw
      obtain ⟨T', hT', hs⟩ := hT w (by simp [hw])
      exact ⟨T', by simp [hT'], hs⟩)
    refine ⟨[L1, L2, Γ] ++ E', ?_, ?_, ?_, ?_⟩
    · simpa [List.append_assoc] using hd'
    · simpa [List.append_assoc] using hX'
    · simp; omega
    · have e1 : derivSize ([L1, L2, Γ] ++ E') = derivSize [L1, L2, Γ] + derivSize E' :=
        derivSize_append _ _
      have e2 : derivSize [L1, L2, Γ] = 5 + 3 * csize Γ := by
        simp only [derivSize, L1, L2, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
          csize, size]
        omega
      have e3 : csize Γ = csize X + vs.length := by
        simp only [Γ, csize_append, csize_map_pos]
      simp only [List.length_cons]
      have : vs.length * (3 * (2 + csize X + vs.length)) ≤ vs.length * (3 * (2 + csize X + (vs.length + 1))) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith


theorem blockT {V : Type} {Φ : Set (Cedent V)} (u v : V) (φs : List (PKFormula V))
    (hmem : and [pos u, pos v] ∈ φs) (hφs : ∀ φ ∈ φs, depth φ ≤ 1) (hor : depth (or φs) ≤ 2)
    (ρ : List (Cedent V)) (hρ : IsPKDerivation 2 Φ ρ) :
    ∃ E : List (Cedent V), IsPKDerivation 2 Φ (ρ ++ E) ∧
      [or φs, neg u, neg v] ∈ ρ ++ E ∧ E.length ≤ 7 ∧
      derivSize E ≤ 7 * (9 + (φs.map size).sum) := by
  have hp : ∀ x : V, depth (pos x : PKFormula V) ≤ 2 := fun x => by simp [depth]
  have hn : ∀ x : V, depth (neg x : PKFormula V) ≤ 2 := fun x => by simp [depth]
  have h1 := isPK_snoc hρ (PKStep.lem u) (by simp [depth])
  have h2 := isPK_snoc h1 (PKStep.weak [pos u, neg u] [pos u, neg u, neg v] (by simp) (by
    intro x hx; simp at hx ⊢; tauto)) (by
    intro φ hφ; simp at hφ; rcases hφ with rfl | rfl | rfl <;> simp [depth])
  have h3 := isPK_snoc h2 (PKStep.lem v) (by simp [depth])
  have h4 := isPK_snoc h3 (PKStep.weak [pos v, neg v] [pos v, neg u, neg v] (by simp) (by
    intro x hx; simp at hx ⊢; tauto)) (by
    intro φ hφ; simp at hφ; rcases hφ with rfl | rfl | rfl <;> simp [depth])
  have h5 := isPK_snoc h4 (PKStep.andI [pos u, pos v] [neg u, neg v] (by
    intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> simp)) (by
    intro φ hφ; simp at hφ; rcases hφ with rfl | rfl | rfl <;> simp [depth])
  have h6 := isPK_snoc h5 (PKStep.weak [and [pos u, pos v], neg u, neg v]
    ([neg u, neg v] ++ φs) (by simp) (by
    intro x hx; simp at hx ⊢; rcases hx with rfl | h | h
    · exact Or.inr (Or.inr hmem)
    · exact Or.inl h
    · exact Or.inr (Or.inl h))) (by
    intro φ hφ; simp at hφ; rcases hφ with rfl | rfl | h
    · simp [depth]
    · simp [depth]
    · have := hφs φ h; omega)
  have h7 := isPK_snoc h6 (PKStep.orI φs [neg u, neg v] (by simp)) (by
    intro φ hφ; simp at hφ; rcases hφ with rfl | rfl | rfl
    · exact hor
    · simp [depth]
    · simp [depth])
  refine ⟨[[pos u, neg u], [pos u, neg u, neg v], [pos v, neg v], [pos v, neg u, neg v],
    [and [pos u, pos v], neg u, neg v], [neg u, neg v] ++ φs, [or φs, neg u, neg v]],
    by simpa [List.append_assoc] using h7, by simp, by simp, ?_⟩
  simp only [derivSize, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, List.map_append,
    List.sum_append, size, List.attach_map_val]
  have : size (or φs) = (φs.map size).sum + 1 := size_or φs
  simp only [size_or] at *
  omega

end RefWPHP.Dev.Size
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.E328

open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size

section
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D : ℕ}

/-- the list of conjunctions inside `P^left_{k,b,c}`. -/
def PL (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b c : Fin W) :
    List (PKFormula (Fin L × Fin W)) :=
  (layerSlots π k).filterMap fun C => ((π.step k C).left?).map fun l => Tpair C l b c

theorem Pleft_eq (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b c : Fin W) :
    Pleft π W k b c = or (PL π W k b c) := rfl

theorem PL_depth (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b c : Fin W) :
    ∀ x ∈ PL π W k b c, depth x ≤ 1 := by
  intro x hx
  simp only [PL, List.mem_filterMap] at hx
  obtain ⟨a, _, h⟩ := hx
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨l, _, rfl⟩ := h
  simp [Tpair, depth]

theorem PL_size (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b c : Fin W) :
    ((PL π W k b c).map size).sum ≤ 4 * L := by
  have hlen : (PL π W k b c).length ≤ L := by
    refine (List.length_filterMap_le _ _).trans ?_
    simp only [layerSlots]
    exact (List.length_filter_le _ _).trans (by simp)
  have hel : ∀ x ∈ (PL π W k b c).map size, x ≤ 4 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [PL, List.mem_filterMap] at hy
    obtain ⟨a, _, h⟩ := hy
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, _, rfl⟩ := h
    simp [Tpair, size]
  have := List.sum_le_card_nsmul _ 4 hel
  simp only [List.length_map, smul_eq_mul] at this
  nlinarith

theorem Pleft_depth (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b c : Fin W) :
    depth (Pleft π W k b c) ≤ 2 := by
  have := depth_or_le (PL π W k b c) 1 (PL_depth π W k b c)
  rw [Pleft_eq]; omega

theorem Pleft_size (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b c : Fin W) :
    size (Pleft π W k b c) ≤ 4 * L + 1 := by
  rw [Pleft_eq, size_or]; have := PL_size π W k b c; omega

theorem Qleft_csize (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) :
    csize (Qleft π W k b) ≤ W * (4 * L + 1) := by
  unfold csize Qleft
  have hel : ∀ x ∈ (((List.finRange W).map fun c => Pleft π W k b c)).map size, x ≤ 4 * L + 1 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨c, _, rfl⟩ := hy
    exact Pleft_size π W k b c
  have := List.sum_le_card_nsmul _ (4 * L + 1) hel
  simpa using this

theorem Qleft_depth (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) :
    ∀ x ∈ Qleft π W k b, depth x ≤ 2 := by
  intro x hx
  simp only [Qleft, List.mem_map] at hx
  obtain ⟨c, _, rfl⟩ := hx
  exact Pleft_depth π W k b c

end

/-- all the T-cedents. -/
theorem Tpieces {V ι : Type} {Φ : Set (Cedent V)} (K : ℕ) (u : V) (w : ι → V)
    (F : ι → List (PKFormula V)) (hmem : ∀ c : ι, and [pos u, pos (w c)] ∈ F c)
    (hdep : ∀ c, ∀ x ∈ F c, depth x ≤ 1) (hor : ∀ c, depth (or (F c)) ≤ 2)
    (hK : ∀ c, 7 * (9 + ((F c).map size).sum) ≤ K) :
    ∀ (cs : List ι) (ρ : List (Cedent V)), IsPKDerivation 2 Φ ρ →
      ∃ E : List (Cedent V), IsPKDerivation 2 Φ (ρ ++ E) ∧
        (∀ c ∈ cs, [or (F c), neg u, neg (w c)] ∈ ρ ++ E) ∧ E.length ≤ 7 * cs.length ∧
        derivSize E ≤ cs.length * K := by
  intro cs
  induction cs with
  | nil =>
    intro ρ hρ
    exact ⟨[], by simpa using hρ, by simp, by simp, by simp [derivSize]⟩
  | cons c cs ih =>
    intro ρ hρ
    obtain ⟨E1, hd1, hm1, hl1, hs1⟩ := blockT (Φ := Φ) u (w c) (F c) (hmem c) (hdep c) (hor c) ρ hρ
    obtain ⟨E2, hd2, hm2, hl2, hs2⟩ := ih (ρ ++ E1) hd1
    refine ⟨E1 ++ E2, by simpa [List.append_assoc] using hd2, ?_, ?_, ?_⟩
    · intro c' hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | h
      · simp only [List.mem_append] at hm1 ⊢; tauto
      · simpa [List.append_assoc] using hm2 c' h
    · simp; omega
    · rw [derivSize_append]
      have := hK c
      simp only [List.length_cons]
      nlinarith

theorem poly_bound (L W : ℕ) :
    W * (7 * (9 + 4 * L)) + (1 + W) + (1 + (1 + W * (4 * L + 1)) + W) +
      W * (3 * (2 + (1 + W * (4 * L + 1)) + W)) + (3 + W * (4 * L + 1)) + 5 ≤ (L + W + 2) ^ 13 := by
  have h1 : W * (7 * (9 + 4 * L)) + (1 + W) + (1 + (1 + W * (4 * L + 1)) + W) +
      W * (3 * (2 + (1 + W * (4 * L + 1)) + W)) + (3 + W * (4 * L + 1)) + 5
      ≤ 600 * (L + W + 2) ^ 3 := by
    nlinarith [Nat.zero_le L, Nat.zero_le W, Nat.zero_le (L * W), Nat.zero_le (L * W * W),
      Nat.zero_le (W * W), Nat.zero_le (W * W * W), Nat.zero_le (L * L), Nat.zero_le (L*L*W),
      Nat.zero_le (L * W * L)]
  have h2 : 600 * (L + W + 2) ^ 3 ≤ (L + W + 2) ^ 13 := by
    have h2' : 2 ≤ L + W + 2 := by omega
    have : 600 ≤ (L + W + 2) ^ 10 :=
      calc 600 ≤ 2 ^ 10 := by norm_num
        _ ≤ (L + W + 2) ^ 10 := Nat.pow_le_pow_left h2' 10
    calc 600 * (L + W + 2) ^ 3 ≤ (L + W + 2) ^ 10 * (L + W + 2) ^ 3 :=
          Nat.mul_le_mul_right _ this
      _ = (L + W + 2) ^ 13 := by ring
  exact h1.trans h2

theorem eq_3_28 : ∃ c₀ : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) (C C' l r : Fin L) (i : Fin n),
    π.used k C = true → π.used k C' = true → π.step k C' = RStep.res i l r →
    ∃ ρ : List (Cedent (Fin L × Fin W)),
      IsPKDerivationOf 2 (phpCNF L W) ρ (neg (C, b) :: neg (C', b) :: Qleft π W k b) ∧
      derivSize ρ ≤ (L + W + 2) ^ c₀ := by
  refine ⟨13, ?_⟩
  intro n m φ L D π W k b C C' l r i hC hC' hst
  have hQd := Qleft_depth π W k b
  have hQs := Qleft_csize π W k b
  have hpb := poly_bound L W
  by_cases hCC : C = C'
  · subst hCC
    let Q := Qleft π W k b
    let Θ : Cedent (Fin L × Fin W) := neg (C, b) :: neg (C, b) :: Q
    let X : Cedent (Fin L × Fin W) := neg (C, b) :: Q
    let vs : List (Fin L × Fin W) := (List.finRange W).map fun c => (l, c)
    let A : Cedent (Fin L × Fin W) := (List.finRange W).map fun j => pos (l, j)
    let Ψ0 : Cedent (Fin L × Fin W) := X ++ vs.map (fun v => (pos v : PKFormula (Fin L × Fin W)))
    have hXd : ∀ x ∈ X, depth x ≤ 2 := by
      intro x hx; simp only [X, List.mem_cons] at hx
      rcases hx with rfl | h
      · simp [depth]
      · exact hQd x h
    have hΘd : ∀ x ∈ Θ, depth x ≤ 2 := by
      intro x hx; simp only [Θ, List.mem_cons] at hx
      rcases hx with rfl | rfl | h
      · simp [depth]
      · simp [depth]
      · exact hQd x h
    have hCl : C ∈ layerSlots π k := by simp [layerSlots, hC]
    have hmem : ∀ c : Fin W, and [pos (C, b), pos (l, c)] ∈ PL π W k b c := by
      intro c
      simp only [PL, List.mem_filterMap]
      exact ⟨C, hCl, by simp [hst, RStep.left?, Tpair]⟩
    obtain ⟨E1, hd1, hm1, hl1, hs1⟩ := Tpieces (Φ := phpCNF L W) (7 * (9 + 4 * L)) (C, b)
      (fun c : Fin W => (l, c)) (fun c => PL π W k b c) hmem (fun c => PL_depth π W k b c)
      (fun c => by have := Pleft_depth π W k b c; rwa [Pleft_eq] at this)
      (fun c => by have := PL_size π W k b c; omega) (List.finRange W) [] (isPK_nil 2 _)
    simp only [List.nil_append] at hd1 hm1
    have hA : A ∈ phpCNF L W := Or.inl ⟨l, rfl⟩
    have d2 := isPK_snoc hd1 (PKStep.hyp A hA) (by
      intro x hx; simp [A] at hx; obtain ⟨a, rfl⟩ := hx; simp [depth])
    have d3 := isPK_snoc d2 (PKStep.weak A Ψ0 (by simp) (by
      intro x hx; simp [A, Ψ0, vs] at hx ⊢; obtain ⟨a, rfl⟩ := hx; exact Or.inr ⟨a, rfl⟩)) (by
      intro x hx; simp only [Ψ0, List.mem_append, List.mem_map] at hx
      rcases hx with h | ⟨a, _, rfl⟩
      · exact hXd x h
      · simp [depth])
    obtain ⟨E3, hd3, hX3, hl3, hs3⟩ := chain (Φ := phpCNF L W) X hXd vs _ d3 (List.mem_append_right _ (List.mem_singleton.2 rfl)) (by
      intro v hv
      simp only [vs, List.mem_map] at hv
      obtain ⟨c, _, rfl⟩ := hv
      refine ⟨[or (PL π W k b c), neg (C, b), neg (l, c)], ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (hm1 c (List.mem_finRange c)))
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [X, List.mem_cons]
        rcases hx with rfl | rfl | rfl
        · exact Or.inr (Or.inr (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl)
    have hfin := isPK_weak_last hd3 hX3 (Δ := Θ) (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hΘd
    refine ⟨_, hfin.1, ?_⟩
    simp only [derivSize_append]
    have hvl : vs.length = W := by simp [vs]
    have hAc : csize A = W := by simp [A, csize, size, Function.comp_def]
    have hXc : csize X = 1 + csize Q := by simp [X, csize_cons, size]
    have hΘc : csize Θ = 2 + csize Q := by simp [Θ, csize_cons, size]; omega
    have hΨ : csize Ψ0 = csize X + W := by simp only [Ψ0, csize_append, csize_map_pos, hvl]
    have hd1' : derivSize ([A] : List (Cedent (Fin L × Fin W))) = 1 + W := by
      simp [derivSize, hAc.symm, csize]
    have e1 : derivSize [A] = 1 + csize A := by simp [derivSize, csize]
    have e2 : derivSize [Ψ0] = 1 + csize Ψ0 := by simp [derivSize, csize]
    have e3 : derivSize [Θ] = 1 + csize Θ := by simp [derivSize, csize]
    rw [hvl] at hs3
    have hlen : (List.finRange W).length = W := by simp
    rw [hlen] at hs1
    have hQs' : csize Q ≤ W * (4 * L + 1) := hQs
    have hmono : W * (3 * (2 + csize X + W)) ≤ W * (3 * (2 + (1 + W * (4 * L + 1)) + W)) :=
      Nat.mul_le_mul_left _ (by omega)
    have : derivSize E1 + derivSize [A] + derivSize [Ψ0] + derivSize E3 + derivSize [Θ] ≤
      W * (7 * (9 + 4 * L)) + (1 + W) + (1 + (1 + W * (4 * L + 1)) + W) +
      W * (3 * (2 + (1 + W * (4 * L + 1)) + W)) + (3 + W * (4 * L + 1)) + 5 := by
      omega
    linarith
  · let Q := Qleft π W k b
    let Θ : Cedent (Fin L × Fin W) := neg (C, b) :: neg (C', b) :: Q
    have hΘd : ∀ x ∈ Θ, depth x ≤ 2 := by
      intro x hx; simp only [Θ, List.mem_cons] at hx
      rcases hx with rfl | rfl | h
      · simp [depth]
      · simp [depth]
      · exact hQd x h
    have hΘc : csize Θ = 2 + csize Q := by simp [Θ, csize_cons, size]; omega
    have hQs' : csize Q ≤ W * (4 * L + 1) := hQs
    let ax : Cedent (Fin L × Fin W) := [neg (C, b), neg (C', b)]
    have hax : ax ∈ phpCNF L W := Or.inr ⟨C, C', b, hCC, rfl⟩
    have d1 : IsPKDerivation 2 (phpCNF L W) [ax] := by
      have := isPK_snoc (isPK_nil 2 (phpCNF L W)) (PKStep.hyp ax hax) (by
        intro x hx; simp [ax] at hx; rcases hx with rfl | rfl <;> simp [depth])
      simpa using this
    have hfin := isPK_weak_last d1 (Γ := ax) (Δ := Θ) (by simp) (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact List.mem_cons_self
      · rcases List.mem_cons.1 h with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact absurd h' (by simp)) hΘd
    refine ⟨_, hfin.1, ?_⟩
    simp only [derivSize_append]
    have e1 : derivSize [ax] = 1 + csize ax := by simp [derivSize, csize]
    have e3 : derivSize [Θ] = 1 + csize Θ := by simp [derivSize, csize]
    have hac : csize ax = 2 := by simp [ax, csize, size]
    omega

end RefWPHP.Dev.E328
end

section
namespace RefWPHP

open PKFormula

theorem chk_eq_3_28 : ∃ c₀ : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) (C C' l r : Fin L) (i : Fin n),
    π.used k C = true → π.used k C' = true → π.step k C' = RStep.res i l r →
    ∃ ρ : List (Cedent (Fin L × Fin W)),
      IsPKDerivationOf 2 (phpCNF L W) ρ (neg (C, b) :: neg (C', b) :: Qleft π W k b) ∧
      derivSize ρ ≤ (L + W + 2) ^ c₀ := RefWPHP.Dev.E328.eq_3_28

end RefWPHP
end

theorem solution : type_of% @RefWPHP.chk_eq_3_28 := @RefWPHP.chk_eq_3_28
