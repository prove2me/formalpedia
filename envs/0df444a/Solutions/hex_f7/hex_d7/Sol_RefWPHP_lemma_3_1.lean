-- Prove2me | solution 1 for RefWPHP.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:01:40.86733+00:00
-- url     : https://prove2.me/submissions/10f831db-5fbf-4760-b2c6-7a655af0a3f1

import Mathlib
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_5a.hex_9f.Def_RefWPHP_LayeredRef
import Definitions.hex_5c.hex_29.Def_RefWPHP_sigma
import Definitions.hex_4d.hex_0d.Def_RefWPHP_refCNF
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

theorem depth_lit_pos {V : Type} (v : V) : depth (pos v) = 0 := by simp [depth]
theorem depth_lit_neg {V : Type} (v : V) : depth (neg v) = 0 := by simp [depth]

theorem depth_or_pos {L W : ℕ} (ps : List (Fin L)) (b : Fin W) :
    depth (or (ps.map fun C => (pos (C, b) : PKFormula (Fin L × Fin W)))) ≤ 1 := by
  have := depth_or_le (ps.map fun C => (pos (C, b) : PKFormula (Fin L × Fin W))) 0 (by
    intro φ hφ; simp at hφ; obtain ⟨a, _, rfl⟩ := hφ; simp [depth])
  simpa using this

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

theorem size_and {V : Type} (l : List (PKFormula V)) : size (and l) = (l.map size).sum + 1 := by
  simp [size, List.attach_map_val]

theorem derivSize_append {V : Type} (ρ E : List (Cedent V)) :
    derivSize (ρ ++ E) = derivSize ρ + derivSize E := by
  simp [derivSize]

end RefWPHP.Dev.Size
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Form
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size

theorem ind {V : Type} {P : PKFormula V → Prop} (hpos : ∀ v, P (pos v)) (hneg : ∀ v, P (neg v))
    (hand : ∀ l, (∀ ψ ∈ l, P ψ) → P (and l)) (hor : ∀ l, (∀ ψ ∈ l, P ψ) → P (or l)) :
    ∀ φ, P φ := by
  intro φ
  induction φ using PKFormula.rec (motive_2 := fun l => ∀ ψ ∈ l, P ψ) with
  | pos v => exact hpos v
  | neg v => exact hneg v
  | and l ih => exact hand l ih
  | or l ih => exact hor l ih
  | nil => rename_i ψ h; simp at h
  | cons a l iha ihl =>
    rename_i ψ h
    rcases List.mem_cons.1 h with rfl | h
    · exact iha
    · exact ihl ψ h

variable {V W : Type}

theorem dual_and (l : List (PKFormula V)) : dual (and l) = or (l.map dual) := by
  simp [dual, List.attach_map_val]
theorem dual_or (l : List (PKFormula V)) : dual (or l) = and (l.map dual) := by
  simp [dual, List.attach_map_val]
theorem dual_pos (v : V) : dual (pos v : PKFormula V) = neg v := by simp [dual]
theorem dual_neg (v : V) : dual (neg v : PKFormula V) = pos v := by simp [dual]

theorem subst_pos (σ : V → PKFormula W) (v : V) : subst σ (pos v) = σ v := by simp [subst]
theorem subst_neg (σ : V → PKFormula W) (v : V) : subst σ (neg v) = dual (σ v) := by simp [subst]

theorem depth_and (l : List (PKFormula V)) : depth (and l) = (l.map depth).foldr max 0 + 1 := by
  simp [depth, List.attach_map_val]
theorem depth_or (l : List (PKFormula V)) : depth (or l) = (l.map depth).foldr max 0 + 1 := by
  simp [depth, List.attach_map_val]

theorem depth_dual (φ : PKFormula V) : depth (dual φ) = depth φ := by
  induction φ using ind with
  | hpos v => simp [dual_pos, depth_lit_pos, depth_lit_neg]
  | hneg v => simp [dual_neg, depth_lit_pos, depth_lit_neg]
  | hand l ih =>
    rw [dual_and, depth_or, depth_and]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha
  | hor l ih =>
    rw [dual_or, depth_and, depth_or]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha

theorem size_dual (φ : PKFormula V) : size (dual φ) = size φ := by
  induction φ using ind with
  | hpos v => simp [dual_pos, size]
  | hneg v => simp [dual_neg, size]
  | hand l ih =>
    rw [dual_and, size_or, size_and]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha
  | hor l ih =>
    rw [dual_or, size_and, size_or]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha

theorem foldr_max_le {l : List ℕ} {d : ℕ} (h : ∀ x ∈ l, x ≤ d) : l.foldr max 0 ≤ d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem depth_and_le (l : List (PKFormula V)) (d : ℕ) (h : ∀ φ ∈ l, depth φ ≤ d) :
    depth (and l) ≤ d + 1 := by
  rw [depth_and]
  have := foldr_max_le (l := l.map depth) (d := d) (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact h a ha)
  omega

end RefWPHP.Dev.Form
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Gadget
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form

variable {V : Type}

theorem step_mono {Φ Φ' : Set (Cedent V)} {prev prev' : List (Cedent V)} {Γ : Cedent V}
    (h : PKStep Φ prev Γ) (hp : prev ⊆ prev') (hΦ : Φ ⊆ Φ') : PKStep Φ' prev' Γ := by
  cases h with
  | hyp Γ h => exact PKStep.hyp Γ (hΦ h)
  | lem v => exact PKStep.lem v
  | andI φs Γ h => exact PKStep.andI φs Γ fun φ hφ => hp (h φ hφ)
  | orI φs Γ h => exact PKStep.orI φs Γ (hp h)
  | weak Γ' _ h hs => exact PKStep.weak Γ' _ (hp h) hs
  | cut1 φ Γ h1 h2 => exact PKStep.cut1 φ Γ (hp h1) (hp h2)
  | cutAnd φs Γ h1 h2 => exact PKStep.cutAnd φs Γ (hp h1) (hp h2)

theorem isPK_append {Φ Φ' : Set (Cedent V)} {d : ℕ} {ρ G : List (Cedent V)}
    (hρ : IsPKDerivation d Φ ρ) (hG : IsPKDerivation d Φ' G) (hΦ : Φ' ⊆ Φ) :
    IsPKDerivation d Φ (ρ ++ G) := by
  intro i hi
  by_cases hlt : i < ρ.length
  · have := hρ i hlt
    rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact this
  · have hj : i - ρ.length < G.length := by simp at hi; omega
    have := hG (i - ρ.length) hj
    have e1 : (ρ ++ G).take i = ρ ++ G.take (i - ρ.length) := by
      rw [List.take_append]; simp [show ρ.length ≤ i by omega]
    have e2 : (ρ ++ G)[i]'hi = G[i - ρ.length]'hj := by
      rw [List.getElem_append_right (by omega)]
    rw [e1, e2]
    exact ⟨step_mono this.1 (fun x hx => by simp [hx]) hΦ, this.2⟩

end RefWPHP.Dev.Gadget
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.SigmaSize
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size

section
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D : ℕ}

theorem size_or_pos {L W : ℕ} (ps : List (Fin L)) (b : Fin W) :
    size (or (ps.map fun C => (pos (C, b) : PKFormula (Fin L × Fin W)))) = ps.length + 1 := by
  rw [size_or]; simp [size, Function.comp_def]

theorem layerSlots_length (π : LayeredRef φ L D) (k : Fin D) : (layerSlots π k).length ≤ L := by
  simp only [layerSlots]
  exact (List.length_filter_le _ _).trans (by simp)

theorem size_E (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) : size (E π W k b) ≤ L + 1 := by
  unfold E; rw [size_or_pos]; have := layerSlots_length π k; simpa using Nat.succ_le_succ this

theorem size_sub_pos {L W : ℕ} (l : List (Fin L)) (len : ℕ) (h : l.length ≤ len) (b : Fin W) :
    size (or (l.map fun C => (pos (C, b) : PKFormula (Fin L × Fin W)))) ≤ len + 1 := by
  rw [size_or_pos]; omega

theorem size_Rsub (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) (i : Fin n) :
    size (Rsub π W k b i) ≤ L + 1 := by
  unfold Rsub
  exact size_sub_pos _ L ((List.length_filter_le _ _).trans (layerSlots_length π k)) b

theorem size_Wsub (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) (A : Fin m) :
    size (Wsub π W k b A) ≤ L + 1 := by
  unfold Wsub
  exact size_sub_pos _ L ((List.length_filter_le _ _).trans (layerSlots_length π k)) b

theorem size_Lsub (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) (ℓ : Lit n) :
    size (Lsub π W k b ℓ) ≤ L + 1 := by
  unfold Lsub
  exact size_sub_pos _ L ((List.length_filter_le _ _).trans (layerSlots_length π k)) b

theorem size_Rall (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) :
    size (Rall π W k b) ≤ n * (L + 1) + 1 := by
  unfold Rall
  rw [size_or]
  have hel : ∀ x ∈ ((List.finRange n).map fun i => Rsub π W k b i).map size, x ≤ L + 1 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, ⟨i, _, rfl⟩, rfl⟩ := hx
    exact size_Rsub π W k b i
  have := List.sum_le_card_nsmul _ (L + 1) hel
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at this
  omega

theorem size_filterMap_T {L W : ℕ} (g : Fin L → Option (Fin L)) (slots : List (Fin L))
    (hs : slots.length ≤ L) (b c : Fin W) :
    size (or (slots.filterMap fun C => (g C).map fun l => Tpair C l b c)) ≤ 4 * L + 1 := by
  rw [size_or]
  have hlen : (slots.filterMap fun C => (g C).map fun l => Tpair C l b c).length ≤ L :=
    (List.length_filterMap_le _ _).trans hs
  have hel : ∀ x ∈ (slots.filterMap fun C => (g C).map fun l => Tpair C l b c).map size, x ≤ 4 := by
    intro x hx
    simp only [List.mem_map, List.mem_filterMap] at hx
    obtain ⟨y, ⟨a, _, h⟩, rfl⟩ := hx
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, _, rfl⟩ := h
    simp [Tpair, size]
  have := List.sum_le_card_nsmul _ 4 hel
  simp only [List.length_map, smul_eq_mul] at this
  nlinarith

theorem size_Pleft (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b c : Fin W) :
    size (Pleft π W k b c) ≤ 4 * L + 1 :=
  size_filterMap_T (fun C => (π.step k C).left?) _ (layerSlots_length π k) b c

theorem size_Pright (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b c : Fin W) :
    size (Pright π W k b c) ≤ 4 * L + 1 :=
  size_filterMap_T (fun C => (π.step k C).right?) _ (layerSlots_length π k) b c

theorem size_atBlock {X : Type} (f : X → ℕ) (b : ℕ) (D W s : ℕ) (B : Fin (s + 1)) (root : X)
    (grid : Fin D → Fin W → X) (other : X) (h1 : f root ≤ b) (h2 : ∀ k c, f (grid k c) ≤ b)
    (h3 : f other ≤ b) : f (atBlock D W s B root grid other) ≤ b := by
  unfold atBlock
  split_ifs with h
  · exact h1
  · cases hg : gridOf D W B.val with
    | none => exact h3
    | some p => exact h2 p.1 p.2

theorem size_sigma (π : LayeredRef φ L D) (s : ℕ) (x : RefVar n m s) :
    size (sigma π s x) ≤ (n + 4) * (L + 1) := by
  have hnl : ∀ a : ℕ, a ≤ L + 1 → a ≤ (n + 4) * (L + 1) := fun a h => by nlinarith
  have hn1 : n * (L + 1) + 1 ≤ (n + 4) * (L + 1) := by nlinarith
  have h4 : 4 * L + 1 ≤ (n + 4) * (L + 1) := by nlinarith
  have h1 : 1 ≤ (n + 4) * (L + 1) := by nlinarith
  have hbot : size (bot : PKFormula (Fin L × Fin (s / D))) ≤ (n + 4) * (L + 1) := by
    simp [bot, size]; exact h1
  have htop : size (top : PKFormula (Fin L × Fin (s / D))) ≤ (n + 4) * (L + 1) := by
    simp [top, size]; exact h1
  cases x with
  | enable B =>
    exact size_atBlock size _ _ _ _ B _ _ _ htop (fun k b => hnl _ (size_E π _ k b)) hbot
  | derived B =>
    exact size_atBlock size _ _ _ _ B _ _ _ htop (fun k b => (size_Rall π _ k b).trans hn1) hbot
  | weak B A =>
    exact size_atBlock size _ _ _ _ B _ _ _ hbot (fun k b => hnl _ (size_Wsub π _ k b A)) hbot
  | lit B ℓ =>
    exact size_atBlock size _ _ _ _ B _ _ _ hbot (fun k b => hnl _ (size_Lsub π _ k b ℓ)) hbot
  | res B i =>
    refine size_atBlock size _ _ _ _ B _ _ _ ?_ (fun k b => hnl _ (size_Rsub π _ k b i)) hbot
    split_ifs
    · exact htop
    · exact hbot
  | lpoint B B' =>
    have hp : ∀ (c : Fin (s / D)), size (pos (π.rootLeft, c) : PKFormula (Fin L × Fin (s / D))) ≤ (n + 4) * (L + 1) := by
      intro c; simp [size]; exact h1
    refine size_atBlock size _ _ _ _ B _ _ _ ?_ ?_ hbot
    · refine size_atBlock size _ _ _ _ B' _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact hp c
      · exact hbot
    · intro k b
      refine size_atBlock size _ _ _ _ B' _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact h4.trans' (size_Pleft π _ k b c) |> fun t => by exact (size_Pleft π _ k b c).trans h4
      · exact hbot
  | rpoint B B' =>
    have hp : ∀ (c : Fin (s / D)), size (pos (π.rootRight, c) : PKFormula (Fin L × Fin (s / D))) ≤ (n + 4) * (L + 1) := by
      intro c; simp [size]; exact h1
    refine size_atBlock size _ _ _ _ B _ _ _ ?_ ?_ hbot
    · refine size_atBlock size _ _ _ _ B' _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact hp c
      · exact hbot
    · intro k b
      refine size_atBlock size _ _ _ _ B' _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact (size_Pright π _ k b c).trans h4
      · exact hbot

end

end RefWPHP.Dev.SigmaSize
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Calc
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget

variable {V : Type} {Φ : Set (Cedent V)} {N : ℕ}

def Sml (N : ℕ) (φ : PKFormula V) : Prop := size φ ≤ N ^ 3 ∧ depth φ ≤ 2

def Cd (N : ℕ) (Γ : Cedent V) : Prop := Γ.length ≤ N ^ 3 ∧ ∀ φ ∈ Γ, Sml N φ

/-- `Γ` has a PK_2-derivation from `Φ` of size at most `N^k`. -/
def Dv (Φ : Set (Cedent V)) (N : ℕ) (Γ : Cedent V) (k : ℕ) : Prop :=
  ∃ ρ : List (Cedent V), IsPKDerivation 2 Φ ρ ∧ Γ ∈ ρ ∧ derivSize ρ ≤ N ^ k

theorem line_le (hN : 4 ≤ N) {Γ : Cedent V} (h : Cd N Γ) : derivSize [Γ] ≤ N ^ 8 := by
  obtain ⟨h1, h2⟩ := h
  have e : derivSize [Γ] = 1 + (Γ.map size).sum := by simp [derivSize]
  have := List.sum_le_card_nsmul (Γ.map size) (N ^ 3) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (h2 y hy).1)
  simp only [List.length_map, smul_eq_mul] at this
  have h6 : (Γ.map size).sum ≤ N ^ 6 :=
    this.trans (by
      calc Γ.length * N ^ 3 ≤ N ^ 3 * N ^ 3 := Nat.mul_le_mul_right _ h1
        _ = N ^ 6 := by ring)
  have h7 : 1 + N ^ 6 ≤ N ^ 7 := by
    have hp : 1 ≤ N ^ 6 := Nat.one_le_pow _ _ (by omega)
    have : N ^ 7 = N * N ^ 6 := by ring
    rw [this]; nlinarith
  have h8 : N ^ 7 ≤ N ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem depth_Cd {Γ : Cedent V} (h : Cd N Γ) : ∀ φ ∈ Γ, depth φ ≤ 2 := fun φ hφ => (h.2 φ hφ).2

theorem add_pow_le (hN : 4 ≤ N) {k j : ℕ} (h : j ≤ k) : N ^ k + N ^ j ≤ N ^ (k + 1) := by
  have h1 : N ^ j ≤ N ^ k := Nat.pow_le_pow_right (by omega) h
  have : N ^ (k + 1) = N * N ^ k := by ring
  rw [this]
  have : 2 * N ^ k ≤ N * N ^ k := Nat.mul_le_mul_right _ (by omega)
  omega

theorem Dv.mono (hN : 4 ≤ N) {Γ : Cedent V} {k j : ℕ} (h : Dv Φ N Γ k) (hkj : k ≤ j) :
    Dv Φ N Γ j := by
  obtain ⟨ρ, h1, h2, h3⟩ := h
  exact ⟨ρ, h1, h2, h3.trans (Nat.pow_le_pow_right (by omega) hkj)⟩

theorem Dv.leaf (hN : 4 ≤ N) {Γ : Cedent V} (hs : PKStep Φ [] Γ) (h : Cd N Γ) : Dv Φ N Γ 8 := by
  have := isPK_snoc (isPK_nil 2 Φ) hs (depth_Cd h)
  exact ⟨[Γ], by simpa using this, by simp, line_le hN h⟩

theorem Dv.hyp (hN : 4 ≤ N) {Γ : Cedent V} (hm : Γ ∈ Φ) (h : Cd N Γ) : Dv Φ N Γ 8 :=
  Dv.leaf hN (PKStep.hyp Γ hm) h

theorem Dv.lem (hN : 4 ≤ N) (v : V) (h : Cd N [pos v, neg v]) : Dv Φ N [pos v, neg v] 8 :=
  Dv.leaf hN (PKStep.lem v) h

theorem Dv.snoc (hN : 4 ≤ N) {ρ : List (Cedent V)} {Γ : Cedent V} {k : ℕ}
    (h1 : IsPKDerivation 2 Φ ρ) (hsz : derivSize ρ ≤ N ^ k) (hk : 8 ≤ k) (hs : PKStep Φ ρ Γ)
    (h : Cd N Γ) : Dv Φ N Γ (k + 1) := by
  refine ⟨ρ ++ [Γ], isPK_snoc h1 hs (depth_Cd h), by simp, ?_⟩
  rw [derivSize_append]
  have := line_le hN h
  have := add_pow_le hN hk
  omega

theorem Dv.weak (hN : 4 ≤ N) {Γ Δ : Cedent V} {k : ℕ} (h : Dv Φ N Γ k) (hk : 8 ≤ k)
    (hs : Γ ⊆ Δ) (hc : Cd N Δ) : Dv Φ N Δ (k + 1) := by
  obtain ⟨ρ, h1, h2, h3⟩ := h
  exact Dv.snoc hN h1 h3 hk (PKStep.weak Γ Δ h2 hs) hc

theorem Dv.orI (hN : 4 ≤ N) {Γ φs : List (PKFormula V)} {k : ℕ} (h : Dv Φ N (Γ ++ φs) k)
    (hk : 8 ≤ k) (hc : Cd N (or φs :: Γ)) : Dv Φ N (or φs :: Γ) (k + 1) := by
  obtain ⟨ρ, h1, h2, h3⟩ := h
  exact Dv.snoc hN h1 h3 hk (PKStep.orI φs Γ h2) hc

theorem Dv.collect (hN : 4 ≤ N) {k : ℕ} :
    ∀ (l : List (Cedent V)), (∀ Γ ∈ l, Dv Φ N Γ k) →
      ∃ ρ : List (Cedent V), IsPKDerivation 2 Φ ρ ∧ (∀ Γ ∈ l, Γ ∈ ρ) ∧
        derivSize ρ ≤ l.length * N ^ k := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], isPK_nil _ _, by simp, by simp [derivSize]⟩
  | cons a t ih =>
    intro h
    obtain ⟨ρa, ha1, ha2, ha3⟩ := h a (by simp)
    obtain ⟨ρt, ht1, ht2, ht3⟩ := ih (fun Γ hΓ => h Γ (by simp [hΓ]))
    refine ⟨ρa ++ ρt, isPK_append ha1 ht1 (fun x hx => hx), ?_, ?_⟩
    · intro Γ hΓ
      rcases List.mem_cons.1 hΓ with rfl | h'
      · simp [ha2]
      · simp [ht2 Γ h']
    · rw [derivSize_append, List.length_cons, Nat.add_mul]; omega

theorem Dv.andI (hN : 4 ≤ N) {φs Γ : List (PKFormula V)} {k : ℕ}
    (h : ∀ φ ∈ φs, Dv Φ N (φ :: Γ) k) (hk : 8 ≤ k) (hlen : φs.length ≤ N)
    (hc : Cd N (and φs :: Γ)) : Dv Φ N (and φs :: Γ) (k + 2) := by
  obtain ⟨ρ, h1, h2, h3⟩ := Dv.collect hN (φs.map fun φ => φ :: Γ) (k := k) (Φ := Φ) (by
    intro Δ hΔ
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hΔ
    exact h φ hφ)
  have hsz : derivSize ρ ≤ N ^ (k + 1) := by
    refine h3.trans ?_
    rw [List.length_map, pow_succ']
    exact Nat.mul_le_mul_right _ hlen
  exact Dv.snoc hN h1 hsz (by omega)
    (PKStep.andI φs Γ fun φ hφ => h2 _ (List.mem_map.2 ⟨φ, hφ, rfl⟩)) hc

theorem Dv.cutAnd (hN : 4 ≤ N) {φs Γ : List (PKFormula V)} {k : ℕ}
    (h1 : Dv Φ N (and φs :: Γ) k) (h2 : Dv Φ N (Γ ++ φs.map dual) k) (hk : 8 ≤ k)
    (hc : Cd N Γ) : Dv Φ N Γ (k + 2) := by
  obtain ⟨ρ, a1, a2, a3⟩ := h1
  obtain ⟨σ, b1, b2, b3⟩ := h2
  have hsz : derivSize (ρ ++ σ) ≤ N ^ (k + 1) := by
    rw [derivSize_append]
    have := add_pow_le hN (le_refl k)
    omega
  exact Dv.snoc hN (isPK_append a1 b1 (fun x hx => hx)) hsz (by omega)
    (PKStep.cutAnd φs Γ (by simp [a2]) (by simp [b2])) hc

/-- `⊤` on its own. -/
theorem Dv.top (hN : 4 ≤ N) {Δ : Cedent V} (hm : and [] ∈ Δ) (hc : Cd N Δ)
    (ht : Cd N ([and []] : Cedent V)) : Dv Φ N Δ 9 := by
  have : Dv Φ N [and []] 8 := Dv.leaf hN (PKStep.andI [] [] (by simp)) ht
  exact this.weak hN (le_refl _) (by simp [hm]) hc

end RefWPHP.Dev.Calc
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.L31
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget
  RefWPHP.Dev.Calc RefWPHP.Dev.SigmaSize

section blocks
variable {X : Type} {D W s : ℕ} {B : Fin (s + 1)} {root other : X} {grid : Fin D → Fin W → X}

theorem atBlock_root (h : B.val = s) : atBlock D W s B root grid other = root := by
  simp [atBlock, h]

theorem atBlock_grid (h : B.val ≠ s) {k : Fin D} {b : Fin W} (hg : gridOf D W B.val = some (k, b)) :
    atBlock D W s B root grid other = grid k b := by
  simp [atBlock, h, hg]

theorem atBlock_other (h : B.val ≠ s) (hg : gridOf D W B.val = none) :
    atBlock D W s B root grid other = other := by
  simp [atBlock, h, hg]

theorem block_cases (D W s : ℕ) (B : Fin (s + 1)) :
    B.val = s ∨ (B.val ≠ s ∧ ∃ k b, gridOf D W B.val = some (k, b)) ∨
      (B.val ≠ s ∧ gridOf D W B.val = none) := by
  by_cases h : B.val = s
  · exact Or.inl h
  · cases hg : gridOf D W B.val with
    | none => exact Or.inr (Or.inr ⟨h, rfl⟩)
    | some p => exact Or.inr (Or.inl ⟨h, p.1, p.2, rfl⟩)

theorem gridOf_val {D W j : ℕ} {k : Fin D} {b : Fin W} (h : gridOf D W j = some (k, b)) :
    j = gridIndex D W k b ∧ j < D * W := by
  unfold gridOf at h
  split_ifs at h with hj
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hW : 0 < W := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  have hD : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  have hq : j / W < D := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have k1 : k.val = D - 1 - j / W := by rw [← h1]
  have b1 : b.val = j % W := by rw [← h2]
  refine ⟨?_, hj⟩
  unfold gridIndex
  have : D - 1 - k.val = j / W := by omega
  rw [this, b1]
  exact (Nat.div_add_mod' j W).symm

theorem gridIndex_lt {D W : ℕ} (k : Fin D) (b : Fin W) : gridIndex D W k b < D * W := by
  unfold gridIndex
  have h1 : D - 1 - k.val + 1 ≤ D := by have := k.isLt; omega
  calc (D - 1 - k.val) * W + b.val < (D - 1 - k.val) * W + W := by have := b.isLt; omega
    _ = (D - 1 - k.val + 1) * W := by ring
    _ ≤ D * W := Nat.mul_le_mul_right _ h1

theorem gridOf_gridIndex {D W : ℕ} (k : Fin D) (b : Fin W) :
    gridOf D W (gridIndex D W k b) = some (k, b) := by
  have hlt := gridIndex_lt k b
  have hW : 0 < W := lt_of_le_of_lt (Nat.zero_le _) b.isLt
  unfold gridOf
  rw [dif_pos hlt]
  have hq : gridIndex D W k b / W = D - 1 - k.val := by
    unfold gridIndex
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
  have hm : gridIndex D W k b % W = b.val := by
    unfold gridIndex
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  simp only [Option.some.injEq, Prod.mk.injEq]
  have := k.isLt
  constructor
  · apply Fin.ext; simp only [hq]; omega
  · apply Fin.ext; simp only [hm]

end blocks

section main
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D : ℕ}

def prem (side : Bool) (st : RStep n m L) : Option (Fin L) := if side then st.left? else st.right?

def Tp (π : LayeredRef φ L D) {W : ℕ} (side : Bool) (k : Fin D) (b c : Fin W) :
    List (PKFormula (Fin L × Fin W)) :=
  (layerSlots π k).filterMap fun C => (prem side (π.step k C)).map fun l => Tpair C l b c

def Ps (π : LayeredRef φ L D) (W : ℕ) (side : Bool) (k : Fin D) (b c : Fin W) :
    PKFormula (Fin L × Fin W) := or (Tp π side k b c)

def rootChild (π : LayeredRef φ L D) (side : Bool) : Fin L :=
  if side then π.rootLeft else π.rootRight

theorem prem_some {side : Bool} {st : RStep n m L} {p : Fin L} (h : prem side st = some p) :
    ∃ i l r, st = RStep.res i l r ∧ p = (if side then l else r) := by
  cases st with
  | ax A => cases side <;> simp [prem, RStep.left?, RStep.right?] at h
  | res i l r =>
    refine ⟨i, l, r, rfl, ?_⟩
    cases side <;> simp [prem, RStep.left?, RStep.right?] at h ⊢ <;> exact h.symm

theorem mem_slots (π : LayeredRef φ L D) (k : Fin D) (C : Fin L) :
    C ∈ layerSlots π k ↔ π.used k C = true := by simp [layerSlots]

theorem mem_Tp (π : LayeredRef φ L D) {W : ℕ} (side : Bool) (k : Fin D) (b c : Fin W)
    {x : PKFormula (Fin L × Fin W)} (h : x ∈ Tp π side k b c) :
    ∃ C p, π.used k C = true ∧ prem side (π.step k C) = some p ∧ x = Tpair C p b c := by
  simp only [Tp, List.mem_filterMap, mem_slots, Option.map_eq_some_iff] at h
  obtain ⟨C, hC, p, hp, rfl⟩ := h
  exact ⟨C, p, hC, hp, rfl⟩

/-- Facts about the premise of a derived clause. -/
theorem prem_facts (π : LayeredRef φ L D) (side : Bool) (k : Fin D) (C p : Fin L)
    (hC : π.used k C = true) (hp : prem side (π.step k C) = some p) :
    ∃ (h : k.val + 1 < D) (j : Fin n), π.used ⟨k.val + 1, h⟩ p = true ∧
      (π.step k C).pivot? = some j ∧
      (π.clause ⟨k.val + 1, h⟩ p).erase (j, side) ⊆ π.clause k C := by
  obtain ⟨i, l, r, hst, hpe⟩ := prem_some hp
  obtain ⟨h, hl, hr, hsub⟩ := π.res_ok k C i l r hC hst
  refine ⟨h, i, ?_, by simp [hst, RStep.pivot?], ?_⟩
  · cases side <;> simp at hpe <;> subst hpe <;> assumption
  · cases side <;> simp at hpe <;> subst hpe
    · exact Finset.union_subset_right hsub
    · exact Finset.union_subset_left hsub

variable (π : LayeredRef φ L D) {W N : ℕ}

abbrev V' (L W : ℕ) : Type := Fin L × Fin W

structure Hyps (N n m L D W : ℕ) : Prop where
  four : 4 ≤ N
  hn : n + 4 ≤ N + 1
  hm : m + 2 ≤ N
  hL : L + 1 ≤ N
  hW : W + 2 ≤ N

variable {π}

theorem small_pos (H : Hyps N n m L D W) (v : V' L W) : Sml N (pos v) := by
  have := H.four
  exact ⟨by simpa [size] using Nat.one_le_pow 3 N (by omega), by simp [depth]⟩
theorem small_neg (H : Hyps N n m L D W) (v : V' L W) : Sml N (neg v) := by
  have := H.four
  exact ⟨by simpa [size] using Nat.one_le_pow 3 N (by omega), by simp [depth]⟩

theorem small_dual {φ : PKFormula (V' L W)} (h : Sml N φ) : Sml N (dual φ) := by
  unfold Sml at *; rwa [size_dual, depth_dual]

theorem le_cube (H : Hyps N n m L D W) {a : ℕ} (h : a ≤ N * N) : a ≤ N ^ 3 := by
  have := H.four
  refine h.trans ?_
  rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem small_of (H : Hyps N n m L D W) {φ : PKFormula (V' L W)} (h : size φ ≤ N * N)
    (hd : depth φ ≤ 2) : Sml N φ := ⟨le_cube H h, hd⟩

theorem small_orpos (H : Hyps N n m L D W) (ps : List (Fin L)) (hps : ps.length ≤ L) (b : Fin W) :
    Sml N (or (ps.map fun C => (pos (C, b) : PKFormula (V' L W)))) := by
  refine small_of H ?_ ?_
  · rw [size_or_pos]
    have := H.hL; have := H.four
    nlinarith
  · have := depth_or_pos (L := L) (W := W) ps b; omega

theorem depth_orpos (ps : List (Fin L)) (b : Fin W) :
    depth (or (ps.map fun C => (pos (C, b) : PKFormula (V' L W)))) ≤ 1 := depth_or_pos ps b

theorem small_E (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D) (b : Fin W) :
    Sml N (E π W k b) := small_orpos H _ (layerSlots_length π k) b
theorem small_Lsub (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D) (b : Fin W)
    (ℓ : Lit n) : Sml N (Lsub π W k b ℓ) :=
  small_orpos H _ ((List.length_filter_le _ _).trans (layerSlots_length π k)) b
theorem small_Rsub (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D) (b : Fin W)
    (i : Fin n) : Sml N (Rsub π W k b i) :=
  small_orpos H _ ((List.length_filter_le _ _).trans (layerSlots_length π k)) b
theorem small_Wsub (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D) (b : Fin W)
    (A : Fin m) : Sml N (Wsub π W k b A) :=
  small_orpos H _ ((List.length_filter_le _ _).trans (layerSlots_length π k)) b

theorem depth_Rall (π : LayeredRef φ L D) (k : Fin D) (b : Fin W) : depth (Rall π W k b) ≤ 2 := by
  unfold Rall
  refine depth_or_le _ 1 ?_
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact depth_orpos _ b

theorem small_Rall (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D) (b : Fin W) :
    Sml N (Rall π W k b) := by
  refine ⟨?_, depth_Rall π k b⟩
  refine (size_Rall π W k b).trans (le_cube H ?_)
  have h1 := H.hL; have h2 := H.hn; have h3 := H.four
  have : n * (L + 1) ≤ (N - 3) * N := Nat.mul_le_mul (by omega) h1
  have e : (N - 3) * N + 3 * N = N * N := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

theorem small_T (H : Hyps N n m L D W) (C p : Fin L) (b c : Fin W) : Sml N (Tpair C p b c) := by
  refine small_of H ?_ ?_
  · have := H.four
    have : 3 ≤ N * N := by nlinarith
    simpa [Tpair, size]
  · simp [Tpair, depth]

theorem depth_T (C p : Fin L) (b c : Fin W) : depth (Tpair C p b c) = 1 := by simp [Tpair, depth]

theorem dual_T (C p : Fin L) (b c : Fin W) : dual (Tpair C p b c) = or [neg (C, b), neg (p, c)] := by
  simp [Tpair, dual]

theorem Tp_length (π : LayeredRef φ L D) (side : Bool) (k : Fin D) (b c : Fin W) :
    (Tp π side k b c).length ≤ L :=
  (List.length_filterMap_le _ _).trans (layerSlots_length π k)

theorem small_Ps (H : Hyps N n m L D W) (π : LayeredRef φ L D) (side : Bool) (k : Fin D)
    (b c : Fin W) : Sml N (Ps π W side k b c) := by
  refine small_of H ?_ ?_
  · have h1 : size (Ps π W side k b c) ≤ 4 * L + 1 := by
      cases side
      · exact size_Pright π W k b c
      · exact size_Pleft π W k b c
    have := H.hL; have := H.four
    nlinarith
  · refine depth_or_le _ 1 ?_
    intro x hx
    obtain ⟨C, p, _, _, rfl⟩ := mem_Tp π side k b c hx
    rw [depth_T]

theorem cd_of (H : Hyps N n m L D W) (Γ : Cedent (V' L W)) (hl : Γ.length ≤ N * N)
    (h : ∀ x ∈ Γ, Sml N x) : Cd N Γ := ⟨le_cube H hl, h⟩

theorem len5 (H : Hyps N n m L D W) {a : ℕ} (h : a ≤ 8) : a ≤ N * N := by
  have := H.four; nlinarith


end main
end RefWPHP.Dev.L31
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.L31
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget
  RefWPHP.Dev.Calc RefWPHP.Dev.SigmaSize

variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D W N : ℕ}

theorem Cd2 (H : Hyps N n m L D W) {a b : PKFormula (V' L W)} (ha : Sml N a) (hb : Sml N b) :
    Cd N [a, b] :=
  cd_of H _ (len5 H (by simp)) (by simp only [List.forall_mem_cons]; exact ⟨ha, hb, by simp⟩)
theorem Cd1 (H : Hyps N n m L D W) {a : PKFormula (V' L W)} (ha : Sml N a) : Cd N [a] :=
  cd_of H _ (len5 H (by simp)) (by simp only [List.forall_mem_cons]; exact ⟨ha, by simp⟩)
theorem Cd3 (H : Hyps N n m L D W) {a b c : PKFormula (V' L W)} (ha : Sml N a) (hb : Sml N b)
    (hc : Sml N c) : Cd N [a, b, c] :=
  cd_of H _ (len5 H (by simp)) (by simp only [List.forall_mem_cons]; exact ⟨ha, hb, hc, by simp⟩)
theorem Cd4 (H : Hyps N n m L D W) {a b c d : PKFormula (V' L W)} (ha : Sml N a) (hb : Sml N b)
    (hc : Sml N c) (hd : Sml N d) : Cd N [a, b, c, d] :=
  cd_of H _ (len5 H (by simp)) (by
    simp only [List.forall_mem_cons]; exact ⟨ha, hb, hc, hd, by simp⟩)

theorem Cd_app (H : Hyps N n m L D W) (Γ Δ : Cedent (V' L W)) (h1 : Γ.length ≤ 4)
    (h2 : Δ.length ≤ N) (a : ∀ x ∈ Γ, Sml N x) (b : ∀ x ∈ Δ, Sml N x) : Cd N (Γ ++ Δ) := by
  refine cd_of H _ ?_ ?_
  · rw [List.length_append]
    have := H.four
    have : 4 * N ≤ N * N := Nat.mul_le_mul_right _ this
    omega
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact a x h
    · exact b x h

theorem inj (H : Hyps N n m L D W) {C C' : Fin L} (h : C ≠ C') (b : Fin W) :
    Dv (phpCNF L W) N [neg (C, b), neg (C', b)] 8 :=
  Dv.hyp H.four (Or.inr ⟨C, C', b, h, rfl⟩) (Cd2 H (small_neg H _) (small_neg H _))

theorem smem_pos (H : Hyps N n m L D W) (ps : List (Fin L)) (b : Fin W) :
    ∀ x ∈ ps.map (fun C => (pos (C, b) : PKFormula (V' L W))), Sml N x := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  exact small_pos H _

/-- `[⋁ p_{C,b}, ¬p_{C,b}]` for `C` in the list. -/
theorem lem_or {Φ : Set (Cedent (V' L W))} (H : Hyps N n m L D W) (ps : List (Fin L))
    (hps : ps.length ≤ L) (b : Fin W) (C : Fin L) (hC : C ∈ ps) :
    Dv Φ N [or (ps.map fun C => (pos (C, b) : PKFormula (V' L W))), neg (C, b)] 10 := by
  have h1 : Dv Φ N [pos (C, b), neg (C, b)] 8 :=
    Dv.lem H.four _ (Cd2 H (small_pos H _) (small_neg H _))
  have h2 : Dv Φ N ([neg (C, b)] ++ ps.map fun C => (pos (C, b) : PKFormula (V' L W))) 9 := by
    refine h1.weak H.four (le_refl _) ?_ ?_
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact List.mem_append_right _ (List.mem_map.2 ⟨C, hC, rfl⟩)
      · simp
    · refine Cd_app H _ _ (by simp) (by simp; have := H.hL; omega) ?_ (smem_pos H ps b)
      simp only [List.forall_mem_cons]; exact ⟨small_neg H _, by simp⟩
  exact h2.orI H.four (by omega) (Cd2 H (small_orpos H ps hps b) (small_neg H _))

theorem dual_orpos (ps : List (Fin L)) (b : Fin W) :
    dual (or (ps.map fun C => (pos (C, b) : PKFormula (V' L W)))) =
      and (ps.map fun C => neg (C, b)) := by
  rw [dual_or, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => dual_pos _

theorem small_andneg (H : Hyps N n m L D W) (ps : List (Fin L)) (hps : ps.length ≤ L)
    (b : Fin W) : Sml N (and (ps.map fun C => (neg (C, b) : PKFormula (V' L W)))) := by
  rw [← dual_orpos]
  exact small_dual (small_orpos H ps hps b)

/-- andI over negative literals `¬p_{C,b}`, `C ∈ ps`. -/
theorem andNeg {Φ : Set (Cedent (V' L W))} (H : Hyps N n m L D W) (ps : List (Fin L))
    (hps : ps.length ≤ L) (b : Fin W) (Γ : Cedent (V' L W)) {k : ℕ} (hk : 8 ≤ k)
    (hc : Cd N (and (ps.map fun C => (neg (C, b) : PKFormula (V' L W))) :: Γ))
    (h : ∀ C ∈ ps, Dv Φ N (neg (C, b) :: Γ) k) :
    Dv Φ N (and (ps.map fun C => (neg (C, b) : PKFormula (V' L W))) :: Γ) (k + 2) := by
  refine Dv.andI H.four ?_ hk (by simp; have := H.hL; omega) hc
  intro x hx
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
  exact h C hC

variable {π : LayeredRef φ L D}

theorem filt_len (π : LayeredRef φ L D) (k : Fin D) (p : Fin L → Bool) :
    ((layerSlots π k).filter p).length ≤ L :=
  (List.length_filter_le _ _).trans (layerSlots_length π k)

/-- (3.6) -/
theorem loc36 (H : Hyps N n m L D W) (π : LayeredRef φ L D) (side : Bool) (k : Fin D)
    (h : k.val + 1 < D) (b c : Fin W) (C C' Dc lC : Fin L) (i : Fin n) (ℓ : Lit n)
    (hC : π.used k C = true) (hlC : prem side (π.step k C) = some lC)
    (hC' : π.used k C' = true) (hpiv : (π.step k C').pivot? = some i)
    (hD : π.used ⟨k.val + 1, h⟩ Dc = true) (hℓ : ℓ ∈ π.clause ⟨k.val + 1, h⟩ Dc)
    (hne : ℓ ≠ (i, side)) :
    Dv (phpCNF L W) N [dual (Tpair C lC b c), neg (C', b), neg (Dc, c), Lsub π W k b ℓ] 14 := by
  have hT : Sml N (or [neg (C, b), neg (lC, c)] : PKFormula (V' L W)) := by
    rw [← dual_T]; exact small_dual (small_T H _ _ _ _)
  have hLs := small_Lsub H π k b ℓ
  rw [dual_T]
  have hcd : Cd N [or [neg (C, b), neg (lC, c)], neg (C', b), neg (Dc, c), Lsub π W k b ℓ] :=
    Cd4 H hT (small_neg H _) (small_neg H _) hLs
  have fin : ∀ (Γ0 : Cedent (V' L W)) (j : ℕ), 8 ≤ j → j ≤ 12 → Dv (phpCNF L W) N Γ0 j →
      Γ0 ⊆ [neg (C', b), neg (Dc, c), Lsub π W k b ℓ] ++ [neg (C, b), neg (lC, c)] →
      Dv (phpCNF L W) N
        [or [neg (C, b), neg (lC, c)], neg (C', b), neg (Dc, c), Lsub π W k b ℓ] 14 := by
    intro Γ0 j hj hj' h0 hs
    have h1 : Dv (phpCNF L W) N
        ([neg (C', b), neg (Dc, c), Lsub π W k b ℓ] ++ [neg (C, b), neg (lC, c)]) (j+1) :=
      h0.weak H.four hj hs (cd_of H _ (len5 H (by simp)) (by
        simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
        exact ⟨small_neg H _, small_neg H _, hLs, small_neg H _, small_neg H _, by simp⟩))
    have h2 := h1.orI H.four (by omega) hcd
    exact h2.mono H.four (by omega)
  by_cases hCC : C' = C
  · subst hCC
    obtain ⟨h', j, hu, hj, hsub⟩ := prem_facts π side k C' lC hC hlC
    have hij : j = i := by rw [hj] at hpiv; simpa using hpiv
    subst hij
    by_cases hDl : Dc = lC
    · subst hDl
      have hℓC : ℓ ∈ π.clause k C' := hsub (Finset.mem_erase.2 ⟨hne, hℓ⟩)
      have h1 := lem_or (Φ := phpCNF L W) H ((layerSlots π k).filter
        fun C => decide (ℓ ∈ π.clause k C)) (filt_len π k _) b C'
        (List.mem_filter.2 ⟨(mem_slots π k C').2 hC, by simpa using hℓC⟩)
      refine fin _ 10 (by omega) (by omega) h1 ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [Lsub]
      · simp
    · refine fin _ 8 (le_refl _) (by omega) (inj H hDl c) ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp
  · refine fin _ 8 (le_refl _) (by omega) (inj H hCC b) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp

/-- (Ref-1)/(Ref-2) on a grid block. -/
theorem grid12 (H : Hyps N n m L D W) (π : LayeredRef φ L D) (side : Bool) (k : Fin D)
    (h : k.val + 1 < D) (b c : Fin W) (i : Fin n) (ℓ : Lit n) (hne : ℓ ≠ (i, side)) :
    Dv (phpCNF L W) N [dual (Ps π W side k b c), dual (Rsub π W k b i),
      dual (Lsub π W ⟨k.val + 1, h⟩ c ℓ), Lsub π W k b ℓ] 23 := by
  have hLs := small_Lsub H π k b ℓ
  let DL := (layerSlots π ⟨k.val + 1, h⟩).filter fun C => decide (ℓ ∈ π.clause ⟨k.val + 1, h⟩ C)
  let RL := (layerSlots π k).filter fun C => decide ((π.step k C).pivot? = some i)
  have eL : dual (Lsub π W ⟨k.val + 1, h⟩ c ℓ) = and (DL.map fun C => neg (C, c)) :=
    dual_orpos _ _
  have eR : dual (Rsub π W k b i) = and (RL.map fun C => neg (C, b)) := dual_orpos _ _
  have eP : dual (Ps π W side k b c) = and ((Tp π side k b c).map dual) := dual_or _
  have sL : Sml N (and (DL.map fun C => (neg (C, c) : PKFormula (V' L W)))) :=
    small_andneg H _ (filt_len π _ _) c
  have sR : Sml N (and (RL.map fun C => (neg (C, b) : PKFormula (V' L W)))) :=
    small_andneg H _ (filt_len π _ _) b
  have sP : Sml N (and ((Tp π side k b c).map dual)) := by
    rw [← eP]; exact small_dual (small_Ps H π side k b c)
  rw [eL, eR, eP]
  have inner : ∀ C lC, π.used k C = true → prem side (π.step k C) = some lC → ∀ C' ∈ RL,
      Dv (phpCNF L W) N [and (DL.map fun C => neg (C, c)), dual (Tpair C lC b c), neg (C', b),
        Lsub π W k b ℓ] 17 := by
    intro C lC hC hlC C' hC'
    have hC'' := List.mem_filter.1 hC'
    have sT : Sml N (dual (Tpair C lC b c)) := small_dual (small_T H _ _ _ _)
    refine andNeg H DL (filt_len π _ _) c _ (k := 15) (by omega)
      (Cd4 H sL sT (small_neg H _) hLs) ?_
    intro Dc hDc
    have hDc' := List.mem_filter.1 hDc
    have base := loc36 H π side k h b c C C' Dc lC i ℓ hC hlC ((mem_slots π k C').1 hC''.1)
      (by simpa using hC''.2) ((mem_slots π _ Dc).1 hDc'.1) (by simpa using hDc'.2) hne
    refine base.weak H.four (by omega) ?_ (Cd4 H (small_neg H _) sT (small_neg H _) hLs)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto
  have middle : ∀ C lC, π.used k C = true → prem side (π.step k C) = some lC →
      Dv (phpCNF L W) N [and (RL.map fun C => neg (C, b)), dual (Tpair C lC b c),
        and (DL.map fun C => neg (C, c)), Lsub π W k b ℓ] 20 := by
    intro C lC hC hlC
    have sT : Sml N (dual (Tpair C lC b c)) := small_dual (small_T H _ _ _ _)
    refine andNeg H RL (filt_len π _ _) b _ (k := 18) (by omega) (Cd4 H sR sT sL hLs) ?_
    intro C' hC'
    refine (inner C lC hC hlC C' hC').weak H.four (by omega) ?_
      (Cd4 H (small_neg H _) sT sL hLs)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto
  refine Dv.andI H.four (k := 21) ?_ (by omega) (by
      simp; have := H.hL; have := Tp_length π side k b c; omega) (Cd4 H sP sR sL hLs)
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  obtain ⟨C, lC, hC, hlC, rfl⟩ := mem_Tp π side k b c ht
  have sT : Sml N (dual (Tpair C lC b c)) := small_dual (small_T H _ _ _ _)
  refine (middle C lC hC hlC).weak H.four (by omega) ?_ (Cd4 H sT sR sL hLs)
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
  tauto

/-- (Ref-3) on a grid block. -/
theorem grid3 (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D) (b : Fin W)
    (A : Fin m) (ℓ : Lit n) (hℓ : ℓ ∈ φ A) :
    Dv (phpCNF L W) N [dual (Wsub π W k b A), Lsub π W k b ℓ] 14 := by
  have hLs := small_Lsub H π k b ℓ
  let WL := (layerSlots π k).filter fun C => decide (π.step k C = RStep.ax A)
  have eW : dual (Wsub π W k b A) = and (WL.map fun C => neg (C, b)) := dual_orpos _ _
  have sW : Sml N (and (WL.map fun C => (neg (C, b) : PKFormula (V' L W)))) :=
    small_andneg H _ (filt_len π _ _) b
  rw [eW]
  refine andNeg H WL (filt_len π _ _) b _ (k := 12) (by omega) (Cd2 H sW hLs) ?_
  intro C hC
  have hC' := List.mem_filter.1 hC
  have hu := (mem_slots π k C).1 hC'.1
  have hℓC : ℓ ∈ π.clause k C := π.ax_ok k C A hu (by simpa using hC'.2) hℓ
  have h1 := lem_or (Φ := phpCNF L W) H ((layerSlots π k).filter
    fun C => decide (ℓ ∈ π.clause k C)) (filt_len π k _) b C
    (List.mem_filter.2 ⟨hC'.1, by simpa using hℓC⟩)
  refine (h1.weak H.four (by omega) ?_ (Cd2 H (small_neg H _) hLs)).mono H.four (by omega)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp [Lsub]
  · simp

def Rl (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) : List (PKFormula (V' L W)) :=
  (List.finRange n).map fun i => Rsub π W k b i

theorem Rall_eq (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) :
    Rall π W k b = or (Rl π W k b) := rfl

theorem Rl_small (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D) (b : Fin W) :
    ∀ x ∈ Rl π W k b, Sml N x := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact small_Rsub H π k b i

theorem Rl_len (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D) (b : Fin W) :
    (Rl π W k b).length + 4 ≤ N + 1 := by
  simp only [Rl, List.length_map, List.length_finRange]; exact H.hn

/-- (Ref-4) on a grid block. -/
theorem grid4 (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D) (b : Fin W) :
    Dv (phpCNF L W) N (dual (Rall π W k b) :: Rl π W k b) 18 := by
  have sA : Sml N (dual (Rall π W k b)) := small_dual (small_Rall H π k b)
  have eR : dual (Rall π W k b) = and ((Rl π W k b).map dual) := dual_or _
  rw [eR] at sA ⊢
  have hlenR := Rl_len H π k b
  have cdR : ∀ x, Sml N x → Cd N (x :: Rl π W k b) := by
    intro x hx
    refine Cd_app H [x] (Rl π W k b) (by simp) (by omega) ?_ (Rl_small H π k b)
    simpa using hx
  refine Dv.andI H.four (k := 16) ?_ (by omega) (by rw [List.length_map]; omega) (cdR _ sA)
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have hr' := hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr'
  let ps := (layerSlots π k).filter fun C => decide ((π.step k C).pivot? = some i)
  have e : dual (Rsub π W k b i) = and (ps.map fun C => neg (C, b)) := dual_orpos _ _
  have sR := small_Rsub H π k b i
  have sD : Sml N (dual (Rsub π W k b i)) := small_dual sR
  have lemR : Dv (phpCNF L W) N (and (ps.map fun C => neg (C, b)) :: [Rsub π W k b i]) 13 := by
    refine andNeg H ps (filt_len π _ _) b _ (k := 11) (by omega)
      (Cd2 H (by rw [← e]; exact sD) sR) ?_
    intro C hC
    refine (lem_or (Φ := phpCNF L W) H ps (filt_len π _ _) b C hC).weak H.four (by omega) ?_
      (Cd2 H (small_neg H _) sR)
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · simp [Rsub, ps]
    · simp
  rw [← e] at lemR
  refine (lemR.weak H.four (by omega) ?_ (cdR _ sD)).mono H.four (by omega)
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · simp
  · exact List.mem_cons_of_mem _ hr

def Wl (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) : List (PKFormula (V' L W)) :=
  (List.finRange m).map fun A => Wsub π W k b A

theorem Wl_small (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D) (b : Fin W) :
    ∀ x ∈ Wl π W k b, Sml N x := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact small_Wsub H π k b i

/-- (Ref-5) on a grid block. -/
theorem grid5 (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D) (b : Fin W) :
    Dv (phpCNF L W) N (dual (E π W k b) :: Rall π W k b :: Wl π W k b) 18 := by
  have sE : Sml N (dual (E π W k b)) := small_dual (small_E H π k b)
  have sRa := small_Rall H π k b
  have eE : dual (E π W k b) = and ((layerSlots π k).map fun C => neg (C, b)) := dual_orpos _ _
  rw [eE] at sE ⊢
  have cd : ∀ x y, Sml N x → Sml N y → Cd N (x :: y :: Wl π W k b) := by
    intro x y hx hy
    refine Cd_app H [x, y] (Wl π W k b) (by simp) ?_ ?_ (Wl_small H π k b)
    · simp [Wl]; have := H.hm; omega
    · simp only [List.forall_mem_cons]; exact ⟨hx, hy, by simp⟩
  refine andNeg H _ (layerSlots_length π k) b _ (k := 16) (by omega) (cd _ _ sE sRa) ?_
  intro C hC
  have sn : Sml N (neg (C, b) : PKFormula (V' L W)) := small_neg H _
  cases hst : π.step k C with
  | ax A =>
    have h1 := lem_or (Φ := phpCNF L W) H ((layerSlots π k).filter
      fun C => decide (π.step k C = RStep.ax A)) (filt_len π k _) b C
      (List.mem_filter.2 ⟨hC, by simpa using hst⟩)
    refine (h1.weak H.four (by omega) ?_ (cd _ _ sn sRa)).mono H.four (by omega)
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨A, List.mem_finRange _, rfl⟩))
    · simp
  | res i l r =>
    have h1 := lem_or (Φ := phpCNF L W) H ((layerSlots π k).filter
      fun C => decide ((π.step k C).pivot? = some i)) (filt_len π k _) b C
      (List.mem_filter.2 ⟨hC, by simp [hst, RStep.pivot?]⟩)
    have hlenR := Rl_len H π k b
    have h2 : Dv (phpCNF L W) N ([neg (C, b)] ++ Rl π W k b) 11 := by
      refine h1.weak H.four (by omega) ?_ ?_
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)
        · simp
      · refine Cd_app H _ _ (by simp) (by omega) ?_ (Rl_small H π k b)
        simpa using sn
    have h3 := h2.orI H.four (by omega) (Cd2 H sRa sn)
    rw [← Rall_eq] at h3
    refine (h3.weak H.four (by omega) ?_ (cd _ _ sn sRa)).mono H.four (by omega)
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> simp

def Ql (π : LayeredRef φ L D) (W : ℕ) (side : Bool) (k : Fin D) (b : Fin W) :
    List (PKFormula (V' L W)) :=
  (List.finRange W).map fun c => Ps π W side k b c

theorem Ql_small (H : Hyps N n m L D W) (π : LayeredRef φ L D) (side : Bool) (k : Fin D)
    (b : Fin W) : ∀ x ∈ Ql π W side k b, Sml N x := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact small_Ps H π side k b i

theorem Cd_Q (H : Hyps N n m L D W) (π : LayeredRef φ L D) (side : Bool) (k : Fin D)
    (b : Fin W) (Γ : Cedent (V' L W)) (hΓ : Γ.length ≤ 4) (s : ∀ x ∈ Γ, Sml N x) :
    Cd N (Γ ++ Ql π W side k b) :=
  Cd_app H _ _ hΓ (by simp [Ql]; have := H.hW; omega) s (Ql_small H π side k b)

/-- (3.28) -/
theorem loc328 (H : Hyps N n m L D W) (π : LayeredRef φ L D) (side : Bool) (k : Fin D)
    (b : Fin W) (C C' l : Fin L) (hC : π.used k C = true)
    (hl : prem side (π.step k C') = some l) :
    Dv (phpCNF L W) N (neg (C', b) :: neg (C, b) :: Ql π W side k b) 19 := by
  have sC : Sml N (neg (C, b) : PKFormula (V' L W)) := small_neg H _
  have sC' : Sml N (neg (C', b) : PKFormula (V' L W)) := small_neg H _
  have cdQ : Cd N (neg (C', b) :: neg (C, b) :: Ql π W side k b) :=
    Cd_Q H π side k b [neg (C', b), neg (C, b)] (by simp)
      (by simp only [List.forall_mem_cons]; exact ⟨sC', sC, by simp⟩)
  by_cases hCC : C = C'
  swap
  · refine ((inj H hCC b).weak H.four (le_refl _) ?_ cdQ).mono H.four (by omega)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp
  subst hCC
  have each : ∀ c : Fin W, Dv (phpCNF L W) N
      (neg (l, c) :: neg (C, b) :: Ql π W side k b) 14 := by
    intro c
    have sl : Sml N (neg (l, c) : PKFormula (V' L W)) := small_neg H _
    have sT := small_T H (N := N) C l b c
    have h1 : Dv (phpCNF L W) N (pos (C, b) :: [neg (C, b), neg (l, c)]) 9 := by
      have e : Dv (phpCNF L W) N [pos (C, b), neg (C, b)] 8 :=
        Dv.lem H.four _ (Cd2 H (small_pos H _) sC)
      exact e.weak H.four (le_refl _) (by simp) (Cd3 H (small_pos H _) sC sl)
    have h2 : Dv (phpCNF L W) N (pos (l, c) :: [neg (C, b), neg (l, c)]) 9 := by
      have e : Dv (phpCNF L W) N [pos (l, c), neg (l, c)] 8 :=
        Dv.lem H.four _ (Cd2 H (small_pos H _) sl)
      exact e.weak H.four (le_refl _) (by simp) (Cd3 H (small_pos H _) sC sl)
    have h3 : Dv (phpCNF L W) N (Tpair C l b c :: [neg (C, b), neg (l, c)]) 11 := by
      refine Dv.andI H.four (k := 9) ?_ (by omega)
        (by have := H.four; simp; omega) (Cd3 H sT sC sl)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h1
      · exact h2
    have h4 : Dv (phpCNF L W) N ([neg (C, b), neg (l, c)] ++ Tp π side k b c) 12 := by
      refine h3.weak H.four (by omega) ?_ (Cd_app H _ _ (by simp)
        (by have := H.hL; have := Tp_length π side k b c; omega)
        (by simp only [List.forall_mem_cons]; exact ⟨sC, sl, by simp⟩) ?_)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | h
        · refine List.mem_append_right _ ?_
          simp only [Tp, List.mem_filterMap]
          exact ⟨C, (mem_slots π k C).2 hC, by simp [hl]⟩
        · exact List.mem_append_left _ h
      · intro x hx
        obtain ⟨C0, p, _, _, rfl⟩ := mem_Tp π side k b c hx
        exact small_T H _ _ _ _
    have sP := small_Ps H π side k b c
    have h5 : Dv (phpCNF L W) N (Ps π W side k b c :: [neg (C, b), neg (l, c)]) 13 :=
      h4.orI H.four (by omega) (Cd3 H sP sC sl)
    refine h5.weak H.four (by omega) ?_ (Cd_Q H π side k b [neg (l, c), neg (C, b)] (by simp)
      (by simp only [List.forall_mem_cons]; exact ⟨sl, sC, by simp⟩))
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      exact List.mem_map.2 ⟨c, List.mem_finRange _, rfl⟩
    · simp
    · simp
  let vs : List (PKFormula (V' L W)) := (List.finRange W).map fun c => neg (l, c)
  have vsl : vs.length ≤ N := by simp [vs]; have := H.hW; omega
  have vs_s : ∀ x ∈ vs, Sml N x := by
    intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact small_neg H _
  have evs : vs.map dual = (List.finRange W).map fun c => (pos (l, c) : PKFormula (V' L W)) := by
    simp only [vs, List.map_map]
    exact List.map_congr_left fun a _ => dual_neg _
  have sAnd : Sml N (and vs) := by
    have : and vs = dual (or ((List.finRange W).map fun c => (pos (l, c) : PKFormula (V' L W)))) := by
      rw [dual_or, List.map_map]; congr 1
      exact List.map_congr_left fun a _ => (dual_pos _).symm
    refine ⟨?_, ?_⟩
    · rw [size_and]
      have : vs.map size = vs.map fun _ => 1 := by
        refine List.map_congr_left fun a ha => ?_
        obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
        simp [size]
      rw [this]
      refine le_cube H ?_
      have e : (vs.map fun _ => 1).sum = vs.length := by simp
      have := H.four
      have : 2 * N ≤ N * N := Nat.mul_le_mul_right _ (by omega)
      omega
    · have := depth_and_le vs 0 (by
        intro x hx; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx; simp [depth])
      omega
  have cdR : Cd N (neg (C, b) :: Ql π W side k b) :=
    Cd_Q H π side k b [neg (C, b)] (by simp) (by simpa using sC)
  have a1 : Dv (phpCNF L W) N (and vs :: neg (C, b) :: Ql π W side k b) 16 := by
    refine Dv.andI H.four (k := 14) ?_ (by omega) vsl
      (Cd_Q H π side k b [and vs, neg (C, b)] (by simp)
        (by simp only [List.forall_mem_cons]; exact ⟨sAnd, sC, by simp⟩))
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    exact each c
  have a2 : Dv (phpCNF L W) N ((neg (C, b) :: Ql π W side k b) ++ vs.map dual) 16 := by
    have ax : (List.finRange W).map (fun c => (pos (l, c) : PKFormula (V' L W))) ∈ phpCNF L W :=
      Or.inl ⟨l, rfl⟩
    have e : Dv (phpCNF L W) N
        ((List.finRange W).map fun c => (pos (l, c) : PKFormula (V' L W))) 8 := by
      refine Dv.hyp H.four ax (cd_of H _ ?_ ?_)
      · simp
        have h1 := H.hW; have := H.four
        have : N ≤ N * N := Nat.le_mul_self N
        omega
      · intro x hx; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx; exact small_pos H _
    rw [evs]
    refine (e.weak H.four (le_refl _) (fun x hx => List.mem_append_right _ hx)
      (cd_of H _ ?_ ?_)).mono H.four (by omega)
    · simp [Ql]
      have h1 := H.hW; have h4 := H.four
      have : 4 * N ≤ N * N := Nat.mul_le_mul_right _ h4
      omega
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact cdR.2 x h
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h; exact small_pos H _
  have a3 := Dv.cutAnd H.four a1 a2 (by omega) cdR
  refine a3.weak H.four (by omega) ?_ cdQ
  exact fun x hx => List.mem_cons_of_mem _ hx

/-- (Ref-6)/(Ref-7) on a grid block with a next layer. -/
theorem grid6 (H : Hyps N n m L D W) (π : LayeredRef φ L D) (side : Bool) (k : Fin D)
    (b : Fin W) :
    Dv (phpCNF L W) N (dual (E π W k b) :: dual (Rall π W k b) :: Ql π W side k b) 26 := by
  have sE : Sml N (dual (E π W k b)) := small_dual (small_E H π k b)
  have sRa : Sml N (dual (Rall π W k b)) := small_dual (small_Rall H π k b)
  have eE : dual (E π W k b) = and ((layerSlots π k).map fun C => neg (C, b)) := dual_orpos _ _
  have eR : dual (Rall π W k b) = and ((Rl π W k b).map dual) := dual_or _
  have cd : ∀ x y, Sml N x → Sml N y → Cd N (x :: y :: Ql π W side k b) := fun x y hx hy =>
    Cd_Q H π side k b [x, y] (by simp)
      (by simp only [List.forall_mem_cons]; exact ⟨hx, hy, by simp⟩)
  rw [eE] at sE ⊢
  refine andNeg H _ (layerSlots_length π k) b _ (k := 24) (by omega) (cd _ _ sE sRa) ?_
  intro C hC
  have hCu := (mem_slots π k C).1 hC
  have sC : Sml N (neg (C, b) : PKFormula (V' L W)) := small_neg H _
  have middle : Dv (phpCNF L W) N (dual (Rall π W k b) :: neg (C, b) :: Ql π W side k b) 23 := by
    rw [eR] at sRa ⊢
    have hlenR := Rl_len H π k b
    refine Dv.andI H.four (k := 21) ?_ (by omega) (by rw [List.length_map]; omega) (cd _ _ sRa sC)
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
    let ps := (layerSlots π k).filter fun C => decide ((π.step k C).pivot? = some i)
    have e : dual (Rsub π W k b i) = and (ps.map fun C => neg (C, b)) := dual_orpos _ _
    have sD : Sml N (dual (Rsub π W k b i)) := small_dual (small_Rsub H π k b i)
    rw [e] at sD ⊢
    refine andNeg H ps (filt_len π _ _) b _ (k := 19) (by omega) (cd _ _ sD sC) ?_
    intro C' hC'
    have hC'' := List.mem_filter.1 hC'
    have hpiv : (π.step k C').pivot? = some i := by simpa using hC''.2
    have : ∃ l, prem side (π.step k C') = some l := by
      cases hst : π.step k C' with
      | ax A => rw [hst] at hpiv; simp [RStep.pivot?] at hpiv
      | res j l r => cases side <;> simp [prem, RStep.left?, RStep.right?]
    obtain ⟨l, hl⟩ := this
    exact loc328 H π side k b C C' l hCu hl
  refine middle.weak H.four (by omega) ?_ (cd _ _ sC sRa)
  intro x hx
  rcases List.mem_cons.1 hx with rfl | h
  · simp
  · rcases List.mem_cons.1 h with rfl | h'
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')

/-- (Ref-6)/(Ref-7) on the deepest layer. -/
theorem grid6last (H : Hyps N n m L D W) (π : LayeredRef φ L D) (k : Fin D)
    (b : Fin W) (h : ¬ k.val + 1 < D) :
    Dv (phpCNF L W) N [dual (Rall π W k b)] 12 := by
  have sRa : Sml N (dual (Rall π W k b)) := small_dual (small_Rall H π k b)
  have eR : dual (Rall π W k b) = and ((Rl π W k b).map dual) := dual_or _
  rw [eR] at sRa ⊢
  have hlenR := Rl_len H π k b
  refine Dv.andI H.four (k := 10) ?_ (by omega) (by rw [List.length_map]; omega) (Cd1 H sRa)
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
  have e : dual (Rsub π W k b i) = and [] := by
    have : (layerSlots π k).filter (fun C => decide ((π.step k C).pivot? = some i)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro C hC hp
      have hu := (mem_slots π k C).1 hC
      cases hst : π.step k C with
      | ax A => rw [hst] at hp; simp [RStep.pivot?] at hp
      | res j l r =>
        obtain ⟨h', _⟩ := π.res_ok k C j l r hu hst
        exact h h'
    unfold Rsub
    rw [this]; simp [dual_or]
  have sD : Sml N (dual (Rsub π W k b i)) := small_dual (small_Rsub H π k b i)
  rw [e] at sD ⊢
  exact (Dv.top H.four (by simp) (Cd1 H sD) (Cd1 H sD)).mono H.four (by omega)

/-- (3.35) and the collection: (Ref-8)/(Ref-9) on a grid block. -/
theorem grid8 (H : Hyps N n m L D W) (π : LayeredRef φ L D) (side : Bool) (k : Fin D)
    (h : k.val + 1 < D) (b c : Fin W) :
    Dv (phpCNF L W) N [dual (E π W k b), dual (Ps π W side k b c), E π W ⟨k.val + 1, h⟩ c] 19 := by
  have sE : Sml N (dual (E π W k b)) := small_dual (small_E H π k b)
  have sE' := small_E H π ⟨k.val + 1, h⟩ c
  have sP : Sml N (dual (Ps π W side k b c)) := small_dual (small_Ps H π side k b c)
  have eE : dual (E π W k b) = and ((layerSlots π k).map fun C => neg (C, b)) := dual_orpos _ _
  have eP : dual (Ps π W side k b c) = and ((Tp π side k b c).map dual) := dual_or _
  have main : ∀ C r, π.used k C = true → prem side (π.step k C) = some r →
      Dv (phpCNF L W) N [dual (E π W k b), dual (Tpair C r b c), E π W ⟨k.val + 1, h⟩ c] 15 := by
    intro C r hC hr
    have sT : Sml N (dual (Tpair C r b c)) := small_dual (small_T H _ _ _ _)
    rw [eE] at sE ⊢
    refine andNeg H _ (layerSlots_length π k) b _ (k := 13) (by omega) (Cd3 H sE sT sE') ?_
    intro C' hC'
    rw [dual_T] at sT ⊢
    have sC : Sml N (neg (C, b) : PKFormula (V' L W)) := small_neg H _
    have sC' : Sml N (neg (C', b) : PKFormula (V' L W)) := small_neg H _
    have sr : Sml N (neg (r, c) : PKFormula (V' L W)) := small_neg H _
    have cdf : Cd N [neg (C', b), or [neg (C, b), neg (r, c)], E π W ⟨k.val + 1, h⟩ c] :=
      Cd3 H sC' sT sE'
    have cd4 : Cd N [neg (C', b), E π W ⟨k.val + 1, h⟩ c, neg (C, b), neg (r, c)] :=
      Cd4 H sC' sE' sC sr
    have fin : ∀ (Γ0 : Cedent (V' L W)) (j : ℕ), 8 ≤ j → j ≤ 10 → Dv (phpCNF L W) N Γ0 j →
        Γ0 ⊆ [neg (C', b), E π W ⟨k.val + 1, h⟩ c] ++ [neg (C, b), neg (r, c)] →
        Dv (phpCNF L W) N
          [neg (C', b), or [neg (C, b), neg (r, c)], E π W ⟨k.val + 1, h⟩ c] 13 := by
      intro Γ0 j hj hj' h0 hs
      have h1 : Dv (phpCNF L W) N
          ([neg (C', b), E π W ⟨k.val + 1, h⟩ c] ++ [neg (C, b), neg (r, c)]) (j + 1) :=
        h0.weak H.four hj hs cd4
      have h2 := h1.orI H.four (by omega) (Cd3 H sT sC' sE')
      refine (h2.weak H.four (by omega) ?_ cdf).mono H.four (by omega)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      tauto
    by_cases hCC : C' = C
    · subst hCC
      obtain ⟨h', j, hu, _, _⟩ := prem_facts π side k C' r hC hr
      have h1 := lem_or (Φ := phpCNF L W) H (layerSlots π ⟨k.val + 1, h⟩)
        (layerSlots_length π _) c r ((mem_slots π _ r).2 hu)
      refine fin _ 10 (by omega) (by omega) h1 ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [E]
      · simp
    · refine fin _ 8 (le_refl _) (by omega) (inj H hCC b) ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp
  rw [eP] at sP ⊢
  have cd : ∀ x, Sml N x → Cd N [x, dual (E π W k b), E π W ⟨k.val + 1, h⟩ c] := fun x hx =>
    Cd3 H hx sE sE'
  have a : Dv (phpCNF L W) N [and ((Tp π side k b c).map dual), dual (E π W k b),
      E π W ⟨k.val + 1, h⟩ c] 18 := by
    refine Dv.andI H.four (k := 16) ?_ (by omega)
      (by rw [List.length_map]; have := H.hL; have := Tp_length π side k b c; omega) (cd _ sP)
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨C, r, hC, hr, rfl⟩ := mem_Tp π side k b c ht
    have sT : Sml N (dual (Tpair C r b c)) := small_dual (small_T H _ _ _ _)
    refine (main C r hC hr).weak H.four (by omega) ?_ (cd _ sT)
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    tauto
  refine a.weak H.four (by omega) ?_ (Cd3 H sE sP sE')
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
  tauto

end RefWPHP.Dev.L31
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.L31
open PKFormula RefVar RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget
  RefWPHP.Dev.Calc RefWPHP.Dev.SigmaSize

variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D W N : ℕ}

theorem root12 (H : Hyps N n m L D W) (π : LayeredRef φ L D) (side : Bool) (c : Fin W)
    (ℓ : Lit n) (hne : ℓ ≠ (π.rootPivot, side)) :
    Dv (phpCNF L W) N [neg (rootChild π side, c), dual (Lsub π W ⟨0, π.pos_depth⟩ c ℓ)] 11 := by
  let DL := (layerSlots π ⟨0, π.pos_depth⟩).filter
    fun C => decide (ℓ ∈ π.clause ⟨0, π.pos_depth⟩ C)
  have eL : dual (Lsub π W ⟨0, π.pos_depth⟩ c ℓ) = and (DL.map fun C => neg (C, c)) :=
    dual_orpos _ _
  have sL : Sml N (and (DL.map fun C => (neg (C, c) : PKFormula (V' L W)))) :=
    small_andneg H _ (filt_len π _ _) c
  have sr : Sml N (neg (rootChild π side, c) : PKFormula (V' L W)) := small_neg H _
  rw [eL]
  have a : Dv (phpCNF L W) N [and (DL.map fun C => neg (C, c)), neg (rootChild π side, c)] 10 := by
    refine andNeg H DL (filt_len π _ _) c _ (k := 8) (le_refl _) (Cd2 H sL sr) ?_
    intro C hC
    have hC' := List.mem_filter.1 hC
    have hℓ : ℓ ∈ π.clause ⟨0, π.pos_depth⟩ C := by simpa using hC'.2
    have hne' : C ≠ rootChild π side := by
      rintro rfl
      have h0 := π.root_ok.2.2
      have : ℓ ∈ (∅ : Finset (Lit n)) := by
        rw [← h0, Finset.mem_union]
        cases side
        · refine Or.inr (Finset.mem_erase.2 ⟨hne, ?_⟩)
          simpa [rootChild] using hℓ
        · refine Or.inl (Finset.mem_erase.2 ⟨hne, ?_⟩)
          simpa [rootChild] using hℓ
      simp at this
    exact inj H hne' c
  refine a.weak H.four (by omega) ?_ (Cd2 H sr sL)
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
  tauto

theorem root_used (π : LayeredRef φ L D) (side : Bool) :
    π.used ⟨0, π.pos_depth⟩ (rootChild π side) = true := by
  cases side
  · exact π.root_ok.2.1
  · exact π.root_ok.1

theorem root6 (H : Hyps N n m L D W) (π : LayeredRef φ L D) (side : Bool) :
    Dv (phpCNF L W) N
      ((List.finRange W).map fun c => (pos (rootChild π side, c) : PKFormula (V' L W))) 8 := by
  refine Dv.hyp H.four (Or.inl ⟨rootChild π side, rfl⟩) (cd_of H _ ?_ ?_)
  · simp
    have h1 := H.hW
    have : N ≤ N * N := Nat.le_mul_self N
    omega
  · intro x hx; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx; exact small_pos H _

theorem root8 (H : Hyps N n m L D W) (π : LayeredRef φ L D) (side : Bool) (c : Fin W) :
    Dv (phpCNF L W) N [E π W ⟨0, π.pos_depth⟩ c, neg (rootChild π side, c)] 10 :=
  lem_or H _ (layerSlots_length π _) c _ ((mem_slots π _ _).2 (root_used π side))

theorem atBlock_ind {X : Type} (P : X → Prop) (D W s : ℕ) (B : Fin (s + 1)) (root : X)
    (grid : Fin D → Fin W → X) (other : X) (h1 : P root) (h2 : ∀ k b, P (grid k b))
    (h3 : P other) : P (atBlock D W s B root grid other) := by
  unfold atBlock
  split_ifs
  · exact h1
  · cases gridOf D W B.val with
    | none => exact h3
    | some p => exact h2 p.1 p.2

theorem depth_sigma (π : LayeredRef φ L D) (s : ℕ) (x : RefVar n m s) :
    depth (sigma π s x) ≤ 2 := by
  have hbot : depth (bot : PKFormula (V' L (s / D))) ≤ 2 := by simp [bot, depth]
  have htop : depth (top : PKFormula (V' L (s / D))) ≤ 2 := by simp [top, depth]
  have hp : ∀ v : V' L (s / D), depth (pos v : PKFormula (V' L (s / D))) ≤ 2 := by
    intro v; simp [depth]
  have hor : ∀ (ps : List (Fin L)) (b : Fin (s / D)),
      depth (or (ps.map fun C => (pos (C, b) : PKFormula (V' L (s / D))))) ≤ 2 :=
    fun ps b => (depth_orpos ps b).trans (by omega)
  have hP : ∀ side k b c, depth (Ps π (s / D) side k b c) ≤ 2 := by
    intro side k b c
    refine depth_or_le _ 1 ?_
    intro x hx
    obtain ⟨C, p, _, _, rfl⟩ := mem_Tp π side k b c hx
    rw [depth_T]
  cases x with
  | enable B => exact atBlock_ind (depth · ≤ 2) _ _ _ _ _ _ _ htop (fun k b => hor _ b) hbot
  | derived B =>
    exact atBlock_ind (depth · ≤ 2) _ _ _ _ _ _ _ htop (fun k b => depth_Rall π k b) hbot
  | weak B A => exact atBlock_ind (depth · ≤ 2) _ _ _ _ _ _ _ hbot (fun k b => hor _ b) hbot
  | lit B ℓ => exact atBlock_ind (depth · ≤ 2) _ _ _ _ _ _ _ hbot (fun k b => hor _ b) hbot
  | res B i =>
    refine atBlock_ind (depth · ≤ 2) _ _ _ _ _ _ _ ?_ (fun k b => hor _ b) hbot
    split_ifs
    · exact htop
    · exact hbot
  | lpoint B B' =>
    refine atBlock_ind (depth · ≤ 2) _ _ _ _ _ _ _ ?_ (fun k b => ?_) hbot
    · refine atBlock_ind (depth · ≤ 2) _ _ _ _ _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact hp _
      · exact hbot
    · refine atBlock_ind (depth · ≤ 2) _ _ _ _ _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact hP true k b c
      · exact hbot
  | rpoint B B' =>
    refine atBlock_ind (depth · ≤ 2) _ _ _ _ _ _ _ ?_ (fun k b => ?_) hbot
    · refine atBlock_ind (depth · ≤ 2) _ _ _ _ _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact hp _
      · exact hbot
    · refine atBlock_ind (depth · ≤ 2) _ _ _ _ _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact hP false k b c
      · exact hbot

/-- The pointer variable on side `side`. -/
def ptr {s : ℕ} (side : Bool) (B B' : Fin (s + 1)) : RefVar n m s :=
  if side then lpoint B B' else rpoint B B'

theorem sigma_ptr (π : LayeredRef φ L D) (s : ℕ) (side : Bool) (B B' : Fin (s + 1)) :
    sigma π s (ptr side B B') = atBlock D (s / D) s B
      (atBlock D (s / D) s B' bot
        (fun k' c => if k'.val = 0 then pos (rootChild π side, c) else bot) bot)
      (fun k b => atBlock D (s / D) s B' bot
        (fun k' c => if k'.val = k.val + 1 then Ps π (s / D) side k b c else bot) bot)
      bot := by
  cases side <;> rfl

theorem dual_bot {V : Type} : dual (bot : PKFormula V) = and [] := by simp [bot, dual_or]

/-- `s` and the parameters. -/
structure Setup (N n m L D s : ℕ) : Prop where
  H : Hyps N n m L D (s / D)
  hs : s + 2 ≤ N
  Ds : D ≤ s

variable {s : ℕ}

theorem sml_sigma (S : Setup N n m L D s) (π : LayeredRef φ L D) (x : RefVar n m s) :
    Sml N (sigma π s x) := by
  refine ⟨?_, depth_sigma π s x⟩
  refine (size_sigma π s x).trans ?_
  have h1 := S.H.hn; have h2 := S.H.hL; have h4 := S.H.four
  have h3 : (n + 4) * (L + 1) ≤ (N + 1) * N := Nat.mul_le_mul h1 h2
  have h5 : (N + 1) * N ≤ N ^ 3 := by
    have h6 : N + 1 ≤ N * N := by
      have : 4 * N ≤ N * N := Nat.mul_le_mul_right _ h4
      omega
    calc (N + 1) * N ≤ (N * N) * N := Nat.mul_le_mul_right _ h6
      _ = N ^ 3 := by ring
  exact h3.trans h5

/-- A substituted clause. -/
def Good (π : LayeredRef φ L D) (s N : ℕ) (Γ : Cedent (RefVar n m s)) : Prop :=
  Dv (phpCNF L (s / D)) N (Γ.map (subst (sigma π s))) 30

variable {π : LayeredRef φ L D}

theorem cd_map (S : Setup N n m L D s) (Γ : Cedent (RefVar n m s))
    (hlen : Γ.length ≤ N * N) (hlit : ∀ x ∈ Γ, ∃ v, x = pos v ∨ x = neg v) :
    Cd N (Γ.map (subst (sigma π s))) := by
  refine cd_of S.H _ (by simpa) ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨v, rfl | rfl⟩ := hlit y hy
  · rw [subst_pos]; exact sml_sigma S π v
  · rw [subst_neg]; exact small_dual (sml_sigma S π v)

theorem finish (S : Setup N n m L D s) {Γ : Cedent (RefVar n m s)}
    (hc : Cd N (Γ.map (subst (sigma π s)))) {Δ : Cedent (V' L (s / D))} {k : ℕ}
    (h : Dv (phpCNF L (s / D)) N Δ k) (hk : 8 ≤ k) (hk' : k ≤ 29)
    (hs : Δ ⊆ Γ.map (subst (sigma π s))) : Good π s N Γ :=
  (h.weak S.H.four hk hs hc).mono S.H.four (by omega)

theorem finish_top (S : Setup N n m L D s) {Γ : Cedent (RefVar n m s)}
    (hc : Cd N (Γ.map (subst (sigma π s))))
    (h : and [] ∈ Γ.map (subst (sigma π s))) : Good π s N Γ := by
  have : Sml N (and [] : PKFormula (V' L (s / D))) := by
    have := S.H.four
    refine small_of S.H ?_ (by simp [depth])
    rw [size_and]; simp; nlinarith
  exact (Dv.top S.H.four h hc (Cd1 S.H this)).mono S.H.four (by omega)

theorem neg_other (S : Setup N n m L D s) {Γ : Cedent (RefVar n m s)}
    (hc : Cd N (Γ.map (subst (sigma π s)))) (v : RefVar n m s) (hv : neg v ∈ Γ)
    (h : sigma π s v = bot) : Good π s N Γ := by
  refine finish_top S hc (List.mem_map.2 ⟨neg v, hv, ?_⟩)
  rw [subst_neg, h, dual_bot]

theorem pos_top (S : Setup N n m L D s) {Γ : Cedent (RefVar n m s)}
    (hc : Cd N (Γ.map (subst (sigma π s)))) (v : RefVar n m s) (hv : pos v ∈ Γ)
    (h : sigma π s v = top) : Good π s N Γ := by
  refine finish_top S hc (List.mem_map.2 ⟨pos v, hv, ?_⟩)
  rw [subst_pos, h]; rfl

theorem mem_pos {Γ : Cedent (RefVar n m s)} {v : RefVar n m s} {f : PKFormula (V' L (s / D))}
    (hv : pos v ∈ Γ) (h : sigma π s v = f) : f ∈ Γ.map (subst (sigma π s)) :=
  List.mem_map.2 ⟨pos v, hv, by rw [subst_pos, h]⟩

theorem mem_neg {Γ : Cedent (RefVar n m s)} {v : RefVar n m s} {f : PKFormula (V' L (s / D))}
    (hv : neg v ∈ Γ) (h : sigma π s v = f) : dual f ∈ Γ.map (subst (sigma π s)) :=
  List.mem_map.2 ⟨neg v, hv, by rw [subst_neg, h]⟩

/-- the block `(0, c)` or `(k, c)`. -/
theorem grid_block (S : Setup N n m L D s) (k : Fin D) (c : Fin (s / D)) :
    ∃ B' : Fin (s + 1), B'.val = gridIndex D (s / D) k c ∧ B'.val < s ∧
      gridOf D (s / D) B'.val = some (k, c) := by
  have h1 := gridIndex_lt k c
  have h2 : D * (s / D) ≤ s := Nat.mul_div_le s D
  refine ⟨⟨gridIndex D (s / D) k c, by omega⟩, rfl, by simp; omega, gridOf_gridIndex k c⟩

theorem ref12 (S : Setup N n m L D s) (side : Bool) (B B' : Fin (s + 1)) (i : Fin n) (ℓ : Lit n)
    (hlt : B' < B) (hne : ℓ ≠ (i, side)) :
    Good π s N [neg (enable B), neg (res B i), neg (ptr side B B'), neg (lit B' ℓ),
      pos (lit B ℓ)] := by
  have H := S.H
  set Γ : Cedent (RefVar n m s) := [neg (enable B), neg (res B i), neg (ptr side B B'),
    neg (lit B' ℓ), pos (lit B ℓ)] with hΓ
  have hc : Cd N (Γ.map (subst (sigma π s))) := cd_map S Γ (len5 H (by simp [hΓ]))
    (by simp [hΓ])
  have m1 : neg (enable B) ∈ Γ := by simp [hΓ]
  have m2 : neg (res B i) ∈ Γ := by simp [hΓ]
  have m3 : neg (ptr side B B') ∈ Γ := by simp [hΓ]
  have m4 : neg (lit B' ℓ) ∈ Γ := by simp [hΓ]
  have m5 : pos (lit B ℓ) ∈ Γ := by simp [hΓ]
  rcases block_cases D (s / D) s B with hB | ⟨hB, k, b, hg⟩ | ⟨hB, hg⟩
  · have eres : sigma π s (res B i) = if i = π.rootPivot then top else bot := atBlock_root hB
    by_cases hi : i = π.rootPivot
    swap
    · exact neg_other S hc _ m2 (by rw [eres, if_neg hi])
    subst hi
    rcases block_cases D (s / D) s B' with hB' | ⟨hB', k', c, hg'⟩ | ⟨hB', hg'⟩
    · exact neg_other S hc _ m3 (by rw [sigma_ptr, atBlock_root hB, atBlock_root hB'])
    · by_cases hk : k'.val = 0
      swap
      · exact neg_other S hc _ m3 (by
          rw [sigma_ptr, atBlock_root hB, atBlock_grid hB' hg', if_neg hk])
      have eP : sigma π s (ptr side B B') = pos (rootChild π side, c) := by
        rw [sigma_ptr, atBlock_root hB, atBlock_grid hB' hg', if_pos hk]
      have ek : k' = ⟨0, π.pos_depth⟩ := Fin.ext hk
      have eL : sigma π s (lit B' ℓ) = Lsub π (s / D) ⟨0, π.pos_depth⟩ c ℓ := by
        rw [← ek]; exact atBlock_grid hB' hg'
      refine finish S hc (root12 H π side c ℓ hne) (by omega) (by omega) ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · have := mem_neg (π := π) m3 eP; rwa [dual_pos] at this
      · exact mem_neg m4 eL
    · exact neg_other S hc _ m3 (by rw [sigma_ptr, atBlock_root hB, atBlock_other hB' hg'])
  · rcases block_cases D (s / D) s B' with hB' | ⟨hB', k', c, hg'⟩ | ⟨hB', hg'⟩
    · exact neg_other S hc _ m3 (by rw [sigma_ptr, atBlock_grid hB hg, atBlock_root hB'])
    · by_cases hk : k'.val = k.val + 1
      swap
      · exact neg_other S hc _ m3 (by
          rw [sigma_ptr, atBlock_grid hB hg, atBlock_grid hB' hg', if_neg hk])
      have h1 : k.val + 1 < D := by rw [← hk]; exact k'.isLt
      have ek : k' = ⟨k.val + 1, h1⟩ := Fin.ext hk
      have eP : sigma π s (ptr side B B') = Ps π (s / D) side k b c := by
        rw [sigma_ptr, atBlock_grid hB hg, atBlock_grid hB' hg', if_pos hk]
      have eL' : sigma π s (lit B' ℓ) = Lsub π (s / D) ⟨k.val + 1, h1⟩ c ℓ := by
        rw [← ek]; exact atBlock_grid hB' hg'
      have eL : sigma π s (lit B ℓ) = Lsub π (s / D) k b ℓ := atBlock_grid hB hg
      have eR : sigma π s (res B i) = Rsub π (s / D) k b i := atBlock_grid hB hg
      refine finish S hc (grid12 H π side k h1 b c i ℓ hne) (by omega) (by omega) ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_neg m3 eP
      · exact mem_neg m2 eR
      · exact mem_neg m4 eL'
      · exact mem_pos m5 eL
    · exact neg_other S hc _ m3 (by rw [sigma_ptr, atBlock_grid hB hg, atBlock_other hB' hg'])
  · exact neg_other S hc _ m1 (atBlock_other hB hg)

theorem ref3 (S : Setup N n m L D s) (B : Fin (s + 1)) (A : Fin m) (ℓ : Lit n)
    (hℓ : ℓ ∈ φ A) : Good π s N [neg (enable B), neg (weak B A), pos (lit B ℓ)] := by
  have H := S.H
  set Γ : Cedent (RefVar n m s) := [neg (enable B), neg (weak B A), pos (lit B ℓ)] with hΓ
  have hc : Cd N (Γ.map (subst (sigma π s))) := cd_map S Γ (len5 H (by simp [hΓ]))
    (by simp [hΓ])
  have m1 : neg (enable B) ∈ Γ := by simp [hΓ]
  have m2 : neg (weak B A) ∈ Γ := by simp [hΓ]
  have m3 : pos (lit B ℓ) ∈ Γ := by simp [hΓ]
  rcases block_cases D (s / D) s B with hB | ⟨hB, k, b, hg⟩ | ⟨hB, hg⟩
  · exact neg_other S hc _ m2 (atBlock_root hB)
  · have eW : sigma π s (weak B A) = Wsub π (s / D) k b A := atBlock_grid hB hg
    have eL : sigma π s (lit B ℓ) = Lsub π (s / D) k b ℓ := atBlock_grid hB hg
    refine finish S hc (grid3 H π k b A ℓ hℓ) (by omega) (by omega) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact mem_neg m2 eW
    · exact mem_pos m3 eL
  · exact neg_other S hc _ m1 (atBlock_other hB hg)

theorem lit_list {s : ℕ} {α : Type} (a b : RefVar n m s) (l : List α) (f : α → RefVar n m s) :
    ∀ x ∈ (neg a :: neg b :: l.map fun i => pos (f i) : Cedent (RefVar n m s)),
      ∃ v, x = pos v ∨ x = neg v := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨a, Or.inr rfl⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨b, Or.inr rfl⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact ⟨f i, Or.inl rfl⟩

theorem ref4 (S : Setup N n m L D s) (B : Fin (s + 1)) :
    Good π s N (neg (enable B) :: neg (derived B) ::
      (List.finRange n).map fun i => pos (res B i)) := by
  have H := S.H
  set Γ : Cedent (RefVar n m s) := neg (enable B) :: neg (derived B) ::
      (List.finRange n).map fun i => pos (res B i) with hΓ
  have hc : Cd N (Γ.map (subst (sigma π s))) := cd_map S Γ (by
      have := H.hn; have : N ≤ N * N := Nat.le_mul_self N
      simp [hΓ]; omega) (lit_list _ _ _ _)
  have m1 : neg (enable B) ∈ Γ := by simp [hΓ]
  have m2 : neg (derived B) ∈ Γ := by simp [hΓ]
  have m3 : ∀ i, pos (res B i) ∈ Γ := by intro i; simp [hΓ]
  rcases block_cases D (s / D) s B with hB | ⟨hB, k, b, hg⟩ | ⟨hB, hg⟩
  · refine pos_top S hc _ (m3 π.rootPivot) ?_
    have e : sigma π s (res B π.rootPivot) = if π.rootPivot = π.rootPivot then top else bot :=
      atBlock_root hB
    rw [e, if_pos rfl]
  · have eD : sigma π s (derived B) = Rall π (s / D) k b := atBlock_grid hB hg
    have eR : ∀ i, sigma π s (res B i) = Rsub π (s / D) k b i := fun i => atBlock_grid hB hg
    refine finish S hc (grid4 H π k b) (by omega) (by omega) ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact mem_neg m2 eD
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact mem_pos (m3 i) (eR i)
  · exact neg_other S hc _ m1 (atBlock_other hB hg)

theorem ref5 (S : Setup N n m L D s) (B : Fin (s + 1)) :
    Good π s N (neg (enable B) :: pos (derived B) ::
      (List.finRange m).map fun A => pos (weak B A)) := by
  have H := S.H
  set Γ : Cedent (RefVar n m s) := neg (enable B) :: pos (derived B) ::
      (List.finRange m).map fun A => pos (weak B A) with hΓ
  have hc : Cd N (Γ.map (subst (sigma π s))) := cd_map S Γ (by
      have := H.hm; have : N ≤ N * N := Nat.le_mul_self N
      simp [hΓ]; omega) (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, Or.inr rfl⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, Or.inl rfl⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨_, Or.inl rfl⟩)
  have m1 : neg (enable B) ∈ Γ := by simp [hΓ]
  have m2 : pos (derived B) ∈ Γ := by simp [hΓ]
  have m3 : ∀ i, pos (weak B i) ∈ Γ := by intro i; simp [hΓ]
  rcases block_cases D (s / D) s B with hB | ⟨hB, k, b, hg⟩ | ⟨hB, hg⟩
  · exact pos_top S hc _ m2 (atBlock_root hB)
  · have eE : sigma π s (enable B) = E π (s / D) k b := atBlock_grid hB hg
    have eD : sigma π s (derived B) = Rall π (s / D) k b := atBlock_grid hB hg
    have eW : ∀ A, sigma π s (weak B A) = Wsub π (s / D) k b A := fun i => atBlock_grid hB hg
    refine finish S hc (grid5 H π k b) (by omega) (by omega) ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact mem_neg m1 eE
    rcases List.mem_cons.1 hx with rfl | hx
    · exact mem_pos m2 eD
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact mem_pos (m3 i) (eW i)
  · exact neg_other S hc _ m1 (atBlock_other hB hg)

theorem ref67 (S : Setup N n m L D s) (side : Bool) (B : Fin (s + 1)) :
    Good π s N (neg (enable B) :: neg (derived B) ::
      ((List.finRange (s + 1)).filter (· < B)).map fun B' => pos (ptr side B B')) := by
  have H := S.H
  set Γ : Cedent (RefVar n m s) := neg (enable B) :: neg (derived B) ::
      ((List.finRange (s + 1)).filter (· < B)).map fun B' => pos (ptr side B B') with hΓ
  have hc : Cd N (Γ.map (subst (sigma π s))) := cd_map S Γ (by
      have h1 := S.hs; have : N ≤ N * N := Nat.le_mul_self N
      have h2 : ((List.finRange (s + 1)).filter (· < B)).length ≤ s + 1 :=
        (List.length_filter_le _ _).trans (by simp)
      have h4 := H.four
      have : 2 * N ≤ N * N := Nat.mul_le_mul_right _ (by omega)
      simp only [hΓ, List.length_cons, List.length_map]; omega) (lit_list _ _ _ _)
  have m1 : neg (enable B) ∈ Γ := by simp [hΓ]
  have m2 : neg (derived B) ∈ Γ := by simp [hΓ]
  have m3 : ∀ B', B' < B → pos (ptr side B B') ∈ Γ := by
    intro B' h
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨B', ?_, rfl⟩))
    exact List.mem_filter.2 ⟨List.mem_finRange _, by simpa using h⟩
  rcases block_cases D (s / D) s B with hB | ⟨hB, k, b, hg⟩ | ⟨hB, hg⟩
  · refine finish S hc (root6 H π side) (by omega) (by omega) ?_
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨B', _, hlt, hg'⟩ := grid_block S ⟨0, π.pos_depth⟩ c
    refine mem_pos (m3 B' (by rw [Fin.lt_def]; omega)) ?_
    rw [sigma_ptr, atBlock_root hB, atBlock_grid (by omega) hg']; rfl
  · have eE : sigma π s (enable B) = E π (s / D) k b := atBlock_grid hB hg
    have eD : sigma π s (derived B) = Rall π (s / D) k b := atBlock_grid hB hg
    by_cases h1 : k.val + 1 < D
    swap
    · refine finish S hc (grid6last H π k b h1) (by omega) (by omega) ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact mem_neg m2 eD
    refine finish S hc (grid6 H π side k b) (by omega) (by omega) ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact mem_neg m1 eE
    rcases List.mem_cons.1 hx with rfl | hx
    · exact mem_neg m2 eD
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨B', hv, hlt, hg'⟩ := grid_block S ⟨k.val + 1, h1⟩ c
    have hBB : B' < B := by
      have e := (gridOf_val hg).1
      rw [Fin.lt_def, hv, e]
      unfold gridIndex
      have e2 : D - 1 - k.val = (D - 1 - (k.val + 1)) + 1 := by omega
      have := c.isLt
      simp only
      rw [e2, Nat.add_mul, Nat.one_mul]
      omega
    refine mem_pos (m3 B' hBB) ?_
    rw [sigma_ptr, atBlock_grid hB hg, atBlock_grid (by omega) hg', if_pos rfl]
  · exact neg_other S hc _ m1 (atBlock_other hB hg)

theorem ref89 (S : Setup N n m L D s) (side : Bool) (B B' : Fin (s + 1)) (hlt : B' < B) :
    Good π s N [neg (enable B), neg (ptr side B B'), pos (enable B')] := by
  have H := S.H
  set Γ : Cedent (RefVar n m s) := [neg (enable B), neg (ptr side B B'), pos (enable B')] with hΓ
  have hc : Cd N (Γ.map (subst (sigma π s))) := cd_map S Γ (len5 H (by simp [hΓ]))
    (by simp [hΓ])
  have m1 : neg (enable B) ∈ Γ := by simp [hΓ]
  have m2 : neg (ptr side B B') ∈ Γ := by simp [hΓ]
  have m3 : pos (enable B') ∈ Γ := by simp [hΓ]
  rcases block_cases D (s / D) s B with hB | ⟨hB, k, b, hg⟩ | ⟨hB, hg⟩
  · rcases block_cases D (s / D) s B' with hB' | ⟨hB', k', c, hg'⟩ | ⟨hB', hg'⟩
    · exact neg_other S hc _ m2 (by rw [sigma_ptr, atBlock_root hB, atBlock_root hB'])
    · by_cases hk : k'.val = 0
      swap
      · exact neg_other S hc _ m2 (by
          rw [sigma_ptr, atBlock_root hB, atBlock_grid hB' hg', if_neg hk])
      have eP : sigma π s (ptr side B B') = pos (rootChild π side, c) := by
        rw [sigma_ptr, atBlock_root hB, atBlock_grid hB' hg', if_pos hk]
      have ek : k' = ⟨0, π.pos_depth⟩ := Fin.ext hk
      have eE : sigma π s (enable B') = E π (s / D) ⟨0, π.pos_depth⟩ c := by
        rw [← ek]; exact atBlock_grid hB' hg'
      refine finish S hc (root8 H π side c) (by omega) (by omega) ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact mem_pos m3 eE
      · have := mem_neg (π := π) m2 eP; rwa [dual_pos] at this
    · exact neg_other S hc _ m2 (by rw [sigma_ptr, atBlock_root hB, atBlock_other hB' hg'])
  · rcases block_cases D (s / D) s B' with hB' | ⟨hB', k', c, hg'⟩ | ⟨hB', hg'⟩
    · exact neg_other S hc _ m2 (by rw [sigma_ptr, atBlock_grid hB hg, atBlock_root hB'])
    · by_cases hk : k'.val = k.val + 1
      swap
      · exact neg_other S hc _ m2 (by
          rw [sigma_ptr, atBlock_grid hB hg, atBlock_grid hB' hg', if_neg hk])
      have h1 : k.val + 1 < D := by rw [← hk]; exact k'.isLt
      have ek : k' = ⟨k.val + 1, h1⟩ := Fin.ext hk
      have eP : sigma π s (ptr side B B') = Ps π (s / D) side k b c := by
        rw [sigma_ptr, atBlock_grid hB hg, atBlock_grid hB' hg', if_pos hk]
      have eE' : sigma π s (enable B') = E π (s / D) ⟨k.val + 1, h1⟩ c := by
        rw [← ek]; exact atBlock_grid hB' hg'
      have eE : sigma π s (enable B) = E π (s / D) k b := atBlock_grid hB hg
      refine finish S hc (grid8 H π side k h1 b c) (by omega) (by omega) ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_neg m1 eE
      · exact mem_neg m2 eP
      · exact mem_pos m3 eE'
    · exact neg_other S hc _ m2 (by rw [sigma_ptr, atBlock_grid hB hg, atBlock_other hB' hg'])
  · exact neg_other S hc _ m1 (atBlock_other hB hg)

theorem ref10 (S : Setup N n m L D s) (ℓ : Lit n) :
    Good π s N [neg (lit (Fin.last s) ℓ)] := by
  have hc : Cd N (([neg (lit (Fin.last s) ℓ)] : Cedent (RefVar n m s)).map
      (subst (sigma π s))) := cd_map S _ (len5 S.H (by simp)) (by simp)
  exact neg_other S hc _ (List.mem_singleton.2 rfl) (atBlock_root rfl)

theorem ref11 (S : Setup N n m L D s) :
    Good π s N ([pos (enable (Fin.last s))] : Cedent (RefVar n m s)) := by
  have hc : Cd N (([pos (enable (Fin.last s))] : Cedent (RefVar n m s)).map
      (subst (sigma π s))) := cd_map S _ (len5 S.H (by simp)) (by simp)
  exact pos_top S hc _ (List.mem_singleton.2 rfl) (atBlock_root rfl)

theorem all_good (S : Setup N n m L D s) : ∀ Γ ∈ refCNF φ s, Good π s N Γ := by
  intro Γ hΓ
  rcases hΓ with ⟨B, B', i, ℓ, h1, h2, rfl⟩ | ⟨B, B', i, ℓ, h1, h2, rfl⟩ |
    ⟨B, A, ℓ, h, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, B', h, rfl⟩ |
    ⟨B, B', h, rfl⟩ | ⟨ℓ, rfl⟩ | rfl
  · exact ref12 S true B B' i ℓ h1 h2
  · exact ref12 S false B B' i ℓ h1 h2
  · exact ref3 S B A ℓ h
  · exact ref4 S B
  · exact ref5 S B
  · exact ref67 S true B
  · exact ref67 S false B
  · exact ref89 S true B B' h
  · exact ref89 S false B B' h
  · exact ref10 S ℓ
  · exact ref11 S

/-- all candidate clauses -/
noncomputable def cands (φ : Fin m → Finset (Lit n)) (s : ℕ) :
    Finset (Cedent (RefVar n m s)) := by
  classical
  exact
  (Finset.univ.image fun x : Fin (s+1) × Fin (s+1) × Fin n × Lit n =>
    [neg (enable x.1), neg (res x.1 x.2.2.1), neg (lpoint x.1 x.2.1),
      neg (lit x.2.1 x.2.2.2), pos (lit x.1 x.2.2.2)]) ∪
  (Finset.univ.image fun x : Fin (s+1) × Fin (s+1) × Fin n × Lit n =>
    [neg (enable x.1), neg (res x.1 x.2.2.1), neg (rpoint x.1 x.2.1),
      neg (lit x.2.1 x.2.2.2), pos (lit x.1 x.2.2.2)]) ∪
  (Finset.univ.image fun x : Fin (s+1) × Fin m × Lit n =>
    [neg (enable x.1), neg (weak x.1 x.2.1), pos (lit x.1 x.2.2)]) ∪
  (Finset.univ.image fun B : Fin (s+1) =>
    neg (enable B) :: neg (derived B) :: (List.finRange n).map fun i => pos (res B i)) ∪
  (Finset.univ.image fun B : Fin (s+1) =>
    neg (enable B) :: pos (derived B) :: (List.finRange m).map fun A => pos (weak B A)) ∪
  (Finset.univ.image fun B : Fin (s+1) =>
    neg (enable B) :: neg (derived B) ::
      ((List.finRange (s + 1)).filter (· < B)).map fun B' => pos (lpoint B B')) ∪
  (Finset.univ.image fun B : Fin (s+1) =>
    neg (enable B) :: neg (derived B) ::
      ((List.finRange (s + 1)).filter (· < B)).map fun B' => pos (rpoint B B')) ∪
  (Finset.univ.image fun x : Fin (s+1) × Fin (s+1) =>
    [neg (enable x.1), neg (lpoint x.1 x.2), pos (enable x.2)]) ∪
  (Finset.univ.image fun x : Fin (s+1) × Fin (s+1) =>
    [neg (enable x.1), neg (rpoint x.1 x.2), pos (enable x.2)]) ∪
  (Finset.univ.image fun ℓ : Lit n => [neg (lit (Fin.last s) ℓ)]) ∪
  {[pos (enable (Fin.last s))]}

theorem refCNF_sub (φ : Fin m → Finset (Lit n)) (s : ℕ) :
    ∀ Γ ∈ refCNF φ s, Γ ∈ cands φ s := by
  intro Γ hΓ
  classical
  unfold cands
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases hΓ with ⟨B, B', i, ℓ, _, _, rfl⟩ | ⟨B, B', i, ℓ, _, _, rfl⟩ |
    ⟨B, A, ℓ, _, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, B', _, rfl⟩ |
    ⟨B, B', _, rfl⟩ | ⟨ℓ, rfl⟩ | rfl
  · iterate 10 left
    exact ⟨(B, B', i, ℓ), rfl⟩
  · iterate 9 left
    right; exact ⟨(B, B', i, ℓ), rfl⟩
  · iterate 8 left
    right; exact ⟨(B, A, ℓ), rfl⟩
  · iterate 7 left
    right; exact ⟨B, rfl⟩
  · iterate 6 left
    right; exact ⟨B, rfl⟩
  · iterate 5 left
    right; exact ⟨B, rfl⟩
  · iterate 4 left
    right; exact ⟨B, rfl⟩
  · iterate 3 left
    right; exact ⟨(B, B'), rfl⟩
  · iterate 2 left
    right; exact ⟨(B, B'), rfl⟩
  · left; right; exact ⟨ℓ, rfl⟩
  · right; rfl

theorem cands_card (S : Setup N n m L D s) (φ : Fin m → Finset (Lit n)) :
    (cands φ s).card ≤ N ^ 7 := by
  classical
  have h4 := S.H.four
  have hs : s + 1 ≤ N := by have := S.hs; omega
  have hn : n ≤ N := by have := S.H.hn; omega
  have hm : m ≤ N := by have := S.H.hm; omega
  have hl : n * 2 ≤ N * N := Nat.mul_le_mul hn (by omega)
  have p5 : ∀ a, a ≤ 5 → N ^ a ≤ N ^ 5 := fun a h => Nat.pow_le_pow_right (by omega) h
  have u : ∀ (A B : Finset (Cedent (RefVar n m s))) (a b : ℕ), A.card ≤ a → B.card ≤ b →
      (A ∪ B).card ≤ a + b := fun A B a b h1 h2 =>
    (Finset.card_union_le A B).trans (Nat.add_le_add h1 h2)
  have im : ∀ {α : Type} [Fintype α] (f : α → Cedent (RefVar n m s)), Fintype.card α ≤ N ^ 5 →
      (Finset.univ.image f).card ≤ N ^ 5 := fun f h =>
    Finset.card_image_le.trans (by simpa using h)
  have c1 : Fintype.card (Fin (s+1) × Fin (s+1) × Fin n × Lit n) ≤ N ^ 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    calc (s+1) * ((s+1) * (n * (n * 2))) ≤ N * (N * (N * (N * N))) :=
          Nat.mul_le_mul hs (Nat.mul_le_mul hs (Nat.mul_le_mul hn hl))
      _ = N ^ 5 := by ring
  have c3 : Fintype.card (Fin (s+1) × Fin m × Lit n) ≤ N ^ 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    refine le_trans ?_ (p5 4 (by omega))
    calc (s+1) * (m * (n * 2)) ≤ N * (N * (N * N)) :=
          Nat.mul_le_mul hs (Nat.mul_le_mul hm hl)
      _ = N ^ 4 := by ring
  have cB : Fintype.card (Fin (s+1)) ≤ N ^ 5 := by
    simp only [Fintype.card_fin]
    exact hs.trans (by simpa using p5 1 (by omega))
  have c2 : Fintype.card (Fin (s+1) × Fin (s+1)) ≤ N ^ 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    refine le_trans ?_ (p5 2 (by omega))
    rw [pow_two]; exact Nat.mul_le_mul hs hs
  have cl : Fintype.card (Lit n) ≤ N ^ 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact hl.trans (by rw [← pow_two]; exact p5 2 (by omega))
  have c0 : ({[pos (enable (Fin.last s))]} : Finset (Cedent (RefVar n m s))).card ≤ N ^ 5 := by
    simp; exact Nat.one_le_pow _ _ (by omega)
  have total : (cands φ s).card ≤ N ^ 5 + N ^ 5 + N ^ 5 + N ^ 5 + N ^ 5 + N ^ 5 + N ^ 5 + N ^ 5 +
      N ^ 5 + N ^ 5 + N ^ 5 := by
    unfold cands
    exact u _ _ _ _ (u _ _ _ _ (u _ _ _ _ (u _ _ _ _ (u _ _ _ _ (u _ _ _ _ (u _ _ _ _
      (u _ _ _ _ (u _ _ _ _ (u _ _ _ _ (im _ c1) (im _ c1)) (im _ c3)) (im _ cB)) (im _ cB))
      (im _ cB)) (im _ cB)) (im _ c2)) (im _ c2)) (im _ cl)) c0
  have h16 : 11 ≤ N ^ 2 := by
    have : 4 * 4 ≤ N * N := Nat.mul_le_mul h4 h4
    rw [pow_two]; omega
  have : 11 * N ^ 5 ≤ N ^ 2 * N ^ 5 := Nat.mul_le_mul_right _ h16
  have e : N ^ 2 * N ^ 5 = N ^ 7 := by ring
  omega

theorem lemma_3_1 : ∃ c₀ : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (s : ℕ), D ≤ s → s < L →
    (∀ x : RefVar n m s, depth (sigma π s x) ≤ 2) ∧
    ∃ ρ : List (Cedent (Fin L × Fin (s / D))),
      IsPKDerivation 2 (phpCNF L (s / D)) ρ ∧
      (∀ Γ ∈ refCNF φ s, Γ.map (subst (sigma π s)) ∈ ρ) ∧
      derivSize ρ ≤ (L + D + s + n + m + 2) ^ c₀ := by
  refine ⟨37, ?_⟩
  intro n m φ L D π s hDs hsL
  refine ⟨depth_sigma π s, ?_⟩
  set N := L + D + s + n + m + 2 with hN
  have hD := π.pos_depth
  have hW : s / D ≤ s := Nat.div_le_self _ _
  have S : Setup N n m L D s :=
    { H := { four := by omega, hn := by omega, hm := by omega, hL := by omega, hW := by omega }
      hs := by omega
      Ds := hDs }
  classical
  let l := ((cands φ s).toList.filter fun Γ => decide (Γ ∈ refCNF φ s)).map
    fun Γ => Γ.map (subst (sigma π s))
  have hl : ∀ Δ ∈ l, Dv (phpCNF L (s / D)) N Δ 30 := by
    intro Δ hΔ
    obtain ⟨Γ, hΓ, rfl⟩ := List.mem_map.1 hΔ
    exact all_good S Γ (by simpa using (List.mem_filter.1 hΓ).2)
  obtain ⟨ρ, h1, h2, h3⟩ := Dv.collect S.H.four l hl
  refine ⟨ρ, h1, ?_, ?_⟩
  · intro Γ hΓ
    refine h2 _ (List.mem_map.2 ⟨Γ, List.mem_filter.2 ⟨?_, by simpa using hΓ⟩, rfl⟩)
    exact Finset.mem_toList.2 (refCNF_sub φ s Γ hΓ)
  · have hlen : l.length ≤ N ^ 7 := by
      simp only [l, List.length_map]
      refine (List.length_filter_le _ _).trans ?_
      rw [Finset.length_toList]
      exact cands_card S φ
    refine h3.trans ((Nat.mul_le_mul_right _ hlen).trans (le_of_eq ?_))
    rw [← pow_add]

end RefWPHP.Dev.L31
end

section
namespace RefWPHP

open PKFormula

theorem chk_lemma_3_1 : ∃ c₀ : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (s : ℕ), D ≤ s → s < L →
    (∀ x : RefVar n m s, depth (sigma π s x) ≤ 2) ∧
    ∃ ρ : List (Cedent (Fin L × Fin (s / D))),
      IsPKDerivation 2 (phpCNF L (s / D)) ρ ∧
      (∀ Γ ∈ refCNF φ s, Γ.map (subst (sigma π s)) ∈ ρ) ∧
      derivSize ρ ≤ (L + D + s + n + m + 2) ^ c₀ := RefWPHP.Dev.L31.lemma_3_1

end RefWPHP
end

theorem solution : type_of% @RefWPHP.chk_lemma_3_1 := @RefWPHP.chk_lemma_3_1
