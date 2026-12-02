-- Prove2me | solution 1 for RefWPHP.eq_3_23
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:58:29.043151+00:00
-- url     : https://prove2.me/submissions/69d6cf1b-fe47-4c8a-95ab-739cd6f862c2

import Mathlib
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_5a.hex_9f.Def_RefWPHP_LayeredRef
import Definitions.hex_5c.hex_29.Def_RefWPHP_sigma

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
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.E323

open PKFormula RefWPHP.Dev.Basic

theorem core {L W : ℕ} (b : Fin W) (C : Fin L) (ps : List (Fin L)) (hC : C ∈ ps) :
    ∃ ρ : List (Cedent (Fin L × Fin W)),
      IsPKDerivation 2 (∅ : Set (Cedent (Fin L × Fin W))) ρ ∧
      [or (ps.map fun C' => pos (C', b)), neg (C, b)] ∈ ρ ∧ ρ.length ≤ 3 := by
  let ps' : List (PKFormula (Fin L × Fin W)) := ps.map fun C' => pos (C', b)
  have hps : ∀ φ ∈ ps', depth φ ≤ 0 := by
    intro φ hφ; simp [ps'] at hφ; obtain ⟨a, _, rfl⟩ := hφ; simp [depth]
  have hor : depth (or ps') ≤ 2 := by
    have := depth_or_le ps' 0 hps; omega
  have hCm : (pos (C, b) : PKFormula (Fin L × Fin W)) ∈ ps' := by
    exact List.mem_map.2 ⟨C, hC, rfl⟩
  let l1 : Cedent (Fin L × Fin W) := [pos (C, b), neg (C, b)]
  let l2 : Cedent (Fin L × Fin W) := neg (C, b) :: ps'
  have d1 : IsPKDerivation 2 (∅ : Set (Cedent (Fin L × Fin W))) [l1] := by
    have := isPK_snoc (isPK_nil 2 ∅) (PKStep.lem (C, b)) (by simp [depth])
    simpa using this
  have d2 := isPK_snoc d1 (PKStep.weak l1 l2 (by simp) (by
    intro x hx; simp [l1, l2] at hx ⊢; rcases hx with rfl | rfl
    · exact Or.inr hCm
    · exact Or.inl rfl)) (by
      intro φ hφ; simp [l2] at hφ; rcases hφ with rfl | h
      · simp [depth]
      · have := hps φ h; omega)
  have d3 := isPK_snoc d2 (PKStep.orI ps' [neg (C, b)] (by simp [l2])) (by
      intro φ hφ; simp at hφ; rcases hφ with rfl | rfl
      · exact hor
      · simp [depth])
  exact ⟨_, d3, by simp [ps'], by simp⟩

theorem eq_3_23 : ∃ c₀ : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) (C : Fin L),
    π.used k C = true →
    ∃ ρ : List (Cedent (Fin L × Fin W)),
      IsPKDerivationOf 2 (∅ : Set (Cedent (Fin L × Fin W))) ρ
        (neg (C, b) :: Rall π W k b :: Wall π W k b) ∧
      ρ.length ≤ c₀ := by
  refine ⟨7, ?_⟩
  intro n m φ L D π W k b C hu
  have hCl : C ∈ layerSlots π k := by simp [layerSlots, hu]
  have hdepthR : ∀ i, depth (Rsub π W k b i) ≤ 1 := by
    intro i
    have := depth_or_le (((layerSlots π k).filter fun C => decide ((π.step k C).pivot? = some i)).map
      fun C => (pos (C, b) : PKFormula (Fin L × Fin W))) 0 (by
        intro φ hφ; simp at hφ; obtain ⟨a, _, rfl⟩ := hφ; simp [depth])
    simpa [Rsub] using this
  have hdepthW : ∀ A, depth (Wsub π W k b A) ≤ 1 := by
    intro A
    have := depth_or_le (((layerSlots π k).filter fun C => decide (π.step k C = RStep.ax A)).map
      fun C => (pos (C, b) : PKFormula (Fin L × Fin W))) 0 (by
        intro φ hφ; simp at hφ; obtain ⟨a, _, rfl⟩ := hφ; simp [depth])
    simpa [Wsub] using this
  have hdR : depth (Rall π W k b) ≤ 2 := by
    have := depth_or_le ((List.finRange n).map fun i => Rsub π W k b i) 1 (by
      intro φ hφ; simp at hφ; obtain ⟨a, rfl⟩ := hφ; exact hdepthR a)
    simpa [Rall] using this
  have hall : ∀ φ' ∈ (neg (C, b) :: Rall π W k b :: Wall π W k b : Cedent (Fin L × Fin W)),
      depth φ' ≤ 2 := by
    intro φ' hφ'
    simp [Wall] at hφ'
    rcases hφ' with rfl | rfl | ⟨A, rfl⟩
    · simp [depth]
    · exact hdR
    · have := hdepthW A; omega
  cases hst : π.step k C with
  | ax A =>
    obtain ⟨ρ, hρ, hmem, hlen⟩ := core b C
      (((layerSlots π k).filter fun C => decide (π.step k C = RStep.ax A))) (by simp [hCl, hst])
    refine ⟨ρ ++ [neg (C, b) :: Rall π W k b :: Wall π W k b], ⟨isPK_snoc hρ
      (PKStep.weak _ _ (by simpa [Wsub] using hmem) ?_) hall, by simp⟩, by simp; omega⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨A, by simp, rfl⟩))
    · simp
  | res i l r =>
    obtain ⟨ρ, hρ, hmem, hlen⟩ := core b C
      (((layerSlots π k).filter fun C => decide ((π.step k C).pivot? = some i))) (by simp [hCl, hst, RStep.pivot?])
    let Rs : List (PKFormula (Fin L × Fin W)) := (List.finRange n).map fun i => Rsub π W k b i
    have hRs : ∀ φ ∈ Rs, depth φ ≤ 2 := by
      intro φ hφ; simp [Rs] at hφ; obtain ⟨a, rfl⟩ := hφ; have := hdepthR a; omega
    have hmem' : [Rsub π W k b i, neg (C, b)] ∈ ρ := by simpa [Rsub] using hmem
    have e1 := isPK_snoc hρ (PKStep.weak _ (neg (C, b) :: Rs) hmem' (by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, by simp, rfl⟩)
      · simp)) (by
        intro φ hφ; simp at hφ; rcases hφ with rfl | h
        · simp [depth]
        · exact hRs φ h)
    have e2 := isPK_snoc e1 (PKStep.orI Rs [neg (C, b)] (by simp)) (by
      intro φ hφ; simp at hφ; rcases hφ with rfl | rfl
      · exact hdR
      · simp [depth])
    have e3 := isPK_snoc e2 (PKStep.weak [Rall π W k b, neg (C, b)]
      (neg (C, b) :: Rall π W k b :: Wall π W k b) (List.mem_append_right _ (by simp [Rall, Rs])) (by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp)) hall
    exact ⟨_, ⟨e3, by simp⟩, by simp; omega⟩

end RefWPHP.Dev.E323
end

section
namespace RefWPHP

open PKFormula

theorem chk_eq_3_23 : ∃ c₀ : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) (C : Fin L),
    π.used k C = true →
    ∃ ρ : List (Cedent (Fin L × Fin W)),
      IsPKDerivationOf 2 (∅ : Set (Cedent (Fin L × Fin W))) ρ
        (neg (C, b) :: Rall π W k b :: Wall π W k b) ∧
      ρ.length ≤ c₀ := RefWPHP.Dev.E323.eq_3_23

end RefWPHP
end

theorem solution : type_of% @RefWPHP.chk_eq_3_23 := @RefWPHP.chk_eq_3_23
