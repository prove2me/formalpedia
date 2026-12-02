-- Prove2me | solution 1 for RefWPHP.eq_3_35
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:02:40.552075+00:00
-- url     : https://prove2.me/submissions/b8748022-fe8c-4225-8d72-182493b1a446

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

theorem depth_or_pos {L W : ℕ} (ps : List (Fin L)) (b : Fin W) :
    depth (or (ps.map fun C => (pos (C, b) : PKFormula (Fin L × Fin W)))) ≤ 1 := by
  have := depth_or_le (ps.map fun C => (pos (C, b) : PKFormula (Fin L × Fin W))) 0 (by
    intro φ hφ; simp at hφ; obtain ⟨a, _, rfl⟩ := hφ; simp [depth])
  simpa using this

end RefWPHP.Dev.Basic
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.E335

open PKFormula RefWPHP.Dev.Basic

theorem eq_3_35 : ∃ c₀ : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (W k : ℕ) (hk : k + 1 < D) (b c : Fin W) (C C' l r : Fin L)
    (i : Fin n),
    π.used ⟨k, by omega⟩ C = true → π.step ⟨k, by omega⟩ C = RStep.res i l r →
    π.used ⟨k, by omega⟩ C' = true →
    ∃ ρ : List (Cedent (Fin L × Fin W)),
      IsPKDerivationOf 2 (phpCNF L W) ρ
        [neg (C', b), dual (Tpair C r b c), E π W ⟨k + 1, hk⟩ c] ∧
      ρ.length ≤ c₀ := by
  refine ⟨6, ?_⟩
  intro n m φ L D π W k hk b c C C' l r i hC hst hC'
  have hdT : dual (Tpair C r b c) = or [neg (C, b), neg (r, c)] := by
    simp [Tpair, dual]
  have hdepT : depth (or [neg (C, b), neg (r, c)] : PKFormula (Fin L × Fin W)) ≤ 2 := by
    have := depth_or_le [(neg (C, b) : PKFormula (Fin L × Fin W)), neg (r, c)] 1 (by
      intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> simp [depth])
    omega
  have hdepT' : depth (or [neg (C, b), neg (r, c)] : PKFormula (Fin L × Fin W)) ≤ 2 := hdepT
  have hdepE : depth (E π W ⟨k + 1, hk⟩ c) ≤ 2 := by
    have := depth_or_pos (layerSlots π ⟨k + 1, hk⟩) c
    unfold E; omega
  have hall : ∀ φ' ∈ ([neg (C', b), dual (Tpair C r b c), E π W ⟨k + 1, hk⟩ c] :
      Cedent (Fin L × Fin W)), depth φ' ≤ 2 := by
    intro φ' hφ'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ'
    rcases hφ' with rfl | rfl | rfl
    · simp [depth]
    · rw [hdT]; exact hdepT
    · exact hdepE
  by_cases hCC : C' = C
  · subst hCC
    obtain ⟨h1, _, hr, _⟩ := π.res_ok ⟨k, by omega⟩ C' i l r hC hst
    have hrl : r ∈ layerSlots π ⟨k + 1, hk⟩ := by simpa [layerSlots] using hr
    let ps : List (PKFormula (Fin L × Fin W)) :=
      (layerSlots π ⟨k + 1, hk⟩).map fun C => pos (C, c)
    have hps : ∀ φ ∈ ps, depth φ ≤ 0 := by
      intro φ hφ; simp [ps] at hφ; obtain ⟨a, _, rfl⟩ := hφ; simp [depth]
    have hpr : (pos (r, c) : PKFormula (Fin L × Fin W)) ∈ ps :=
      List.mem_map.2 ⟨r, hrl, rfl⟩
    let l1 : Cedent (Fin L × Fin W) := [pos (r, c), neg (r, c)]
    let l2 : Cedent (Fin L × Fin W) := neg (C', b) :: neg (r, c) :: ps
    let l3 : Cedent (Fin L × Fin W) := [E π W ⟨k + 1, hk⟩ c, neg (C', b), neg (r, c)]
    let l4 : Cedent (Fin L × Fin W) := [or [neg (C', b), neg (r, c)], neg (C', b),
      E π W ⟨k + 1, hk⟩ c]
    have d1 : IsPKDerivation 2 (phpCNF L W) [l1] := by
      have := isPK_snoc (isPK_nil 2 (phpCNF L W)) (PKStep.lem (r, c)) (by simp [depth])
      simpa using this
    have d2 := isPK_snoc d1 (PKStep.weak l1 l2 (by simp) (by
      intro x hx; simp [l1, l2] at hx ⊢; rcases hx with rfl | rfl
      · exact Or.inr (Or.inr hpr)
      · simp)) (by
        intro φ hφ; simp [l2] at hφ; rcases hφ with rfl | rfl | h
        · simp [depth]
        · simp [depth]
        · have := hps φ h; omega)
    have d3 := isPK_snoc d2 (PKStep.orI ps [neg (C', b), neg (r, c)] (by simp [l2])) (by
      intro φ hφ; simp [l3] at hφ; rcases hφ with rfl | rfl | rfl
      · exact hdepE
      · simp [depth]
      · simp [depth])
    let l3b : Cedent (Fin L × Fin W) :=
      [neg (C', b), E π W ⟨k + 1, hk⟩ c, neg (C', b), neg (r, c)]
    have d3b := isPK_snoc d3 (PKStep.weak l3 l3b (List.mem_append_right _ (List.mem_singleton.2 rfl)) (by
      intro x hx; simp [l3, l3b] at hx ⊢; tauto)) (by
      intro φ hφ; simp [l3b] at hφ; rcases hφ with rfl | rfl | rfl | rfl
      · simp [depth]
      · exact hdepE
      · simp [depth]
      · simp [depth])
    have d4 := isPK_snoc d3b (PKStep.orI [neg (C', b), neg (r, c)] [neg (C', b), E π W ⟨k + 1, hk⟩ c]
      (by simp [l3b])) (by
      intro φ hφ; simp [l4] at hφ; rcases hφ with rfl | rfl | rfl
      · exact hdepT
      · simp [depth]
      · exact hdepE)
    rw [hdT]
    have := isPK_weak_last d4 (Γ := l4) (Δ := [neg (C', b), or [neg (C', b), neg (r, c)],
      E π W ⟨k + 1, hk⟩ c]) (by simp [l4]) (by
        intro x hx; simp [l4] at hx ⊢; tauto) (by
        intro φ hφ; simp at hφ; rcases hφ with rfl | rfl | rfl
        · simp [depth]
        · exact hdepT
        · exact hdepE)
    refine ⟨_, this.1, ?_⟩
    rw [this.2]; simp
  · let l1 : Cedent (Fin L × Fin W) := [neg (C', b), neg (C, b)]
    have hax : l1 ∈ phpCNF L W := Or.inr ⟨C', C, b, hCC, rfl⟩
    let l1b : Cedent (Fin L × Fin W) := [neg (C', b), neg (C, b), neg (r, c)]
    let l2 : Cedent (Fin L × Fin W) := [or [neg (C, b), neg (r, c)], neg (C', b)]
    have d1 : IsPKDerivation 2 (phpCNF L W) [l1] := by
      have := isPK_snoc (isPK_nil 2 (phpCNF L W)) (PKStep.hyp l1 hax) (by simp [l1, depth])
      simpa using this
    have d1b := isPK_snoc d1 (PKStep.weak l1 l1b (by simp) (by
      intro x hx; simp [l1, l1b] at hx ⊢; tauto)) (by
      intro φ hφ; simp [l1b] at hφ; rcases hφ with rfl | rfl | rfl <;> simp [depth])
    have d2 := isPK_snoc d1b (PKStep.orI [neg (C, b), neg (r, c)] [neg (C', b)]
      (by simp [l1b])) (by
      intro φ hφ; simp [l2] at hφ; rcases hφ with rfl | rfl
      · exact hdepT'
      · simp [depth])
    rw [hdT]
    have := isPK_weak_last d2 (Γ := l2) (Δ := [neg (C', b), or [neg (C, b), neg (r, c)],
      E π W ⟨k + 1, hk⟩ c]) (by simp [l2]) (by
        intro x hx; simp [l2] at hx ⊢; tauto) (by
        intro φ hφ; simp at hφ; rcases hφ with rfl | rfl | rfl
        · simp [depth]
        · exact hdepT'
        · exact hdepE)
    refine ⟨_, this.1, ?_⟩
    rw [this.2]; simp

end RefWPHP.Dev.E335
end

section
namespace RefWPHP

open PKFormula

theorem chk_eq_3_35 : ∃ c₀ : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (W k : ℕ) (hk : k + 1 < D) (b c : Fin W) (C C' l r : Fin L)
    (i : Fin n),
    π.used ⟨k, by omega⟩ C = true → π.step ⟨k, by omega⟩ C = RStep.res i l r →
    π.used ⟨k, by omega⟩ C' = true →
    ∃ ρ : List (Cedent (Fin L × Fin W)),
      IsPKDerivationOf 2 (phpCNF L W) ρ
        [neg (C', b), dual (Tpair C r b c), E π W ⟨k + 1, hk⟩ c] ∧
      ρ.length ≤ c₀ := RefWPHP.Dev.E335.eq_3_35

end RefWPHP
end

theorem solution : type_of% @RefWPHP.chk_eq_3_35 := @RefWPHP.chk_eq_3_35
