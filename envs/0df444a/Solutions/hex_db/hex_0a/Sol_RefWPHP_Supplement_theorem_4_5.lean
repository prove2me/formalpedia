-- Prove2me | solution 1 for RefWPHP.Supplement.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:13:24.732153+00:00
-- url     : https://prove2.me/submissions/a8374097-0371-472c-9f16-13f0e4e4afaa

import Mathlib
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_5a.hex_9f.Def_RefWPHP_LayeredRef
import Definitions.hex_5c.hex_29.Def_RefWPHP_sigma
import Definitions.hex_dd.hex_a6.Def_RefWPHP_phpCNF
import Definitions.hex_4d.hex_0d.Def_RefWPHP_refCNF
import Theorems.hex_3f.hex_31.Thm_RefWPHP_eq_3_39
import Theorems.hex_50.hex_ce.Thm_RefWPHP_theorem_3_2
import Definitions.hex_b4.hex_8f.Def_RefWPHP_Supplement_WPHPHypothesis
import Definitions.hex_73.hex_da.Def_RefWPHP_Supplement_Unsat
import Definitions.hex_71.hex_4a.Def_RefWPHP_Supplement_ResRefutation
import Definitions.hex_50.hex_59.Def_RefWPHP_Supplement_IsNaturallyTight
import Definitions.hex_00.hex_65.Def_RefWPHP_Supplement_IsMaximallyHard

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

theorem isPK_depth_mono {Φ : Set (Cedent V)} {d d' : ℕ} {ρ : List (Cedent V)}
    (h : IsPKDerivation d Φ ρ) (hd : d ≤ d') : IsPKDerivation d' Φ ρ :=
  fun i hi => ⟨(h i hi).1, fun φ hφ => ((h i hi).2 φ hφ).trans hd⟩

end RefWPHP.Dev.Gadget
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

end RefWPHP.Dev.Calc
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Amp
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget
  RefWPHP.Dev.Calc

variable {M W B N : ℕ}

def pr (hWB : W * B ≤ M) (h : Fin W) (b : Fin B) : Fin M :=
  Fin.castLE hWB (finProdFinEquiv (h, b))

theorem pr_inj (hWB : W * B ≤ M) {h h' : Fin W} {b b' : Fin B} (e : pr hWB h b = pr hWB h' b') :
    h = h' ∧ b = b' := by
  have := finProdFinEquiv.injective (Fin.castLE_injective hWB e)
  simpa using this

def T2 (hWB : W * B ≤ M) (a : Fin M) (b : Fin B) (h j : Fin W) : PKFormula (Fin M × Fin W) :=
  and [pos (a, h), pos (pr hWB h b, j)]

def sg (hWB : W * B ≤ M) (x : Fin (M * B) × Fin W) : PKFormula (Fin M × Fin W) :=
  or ((List.finRange W).map fun h =>
    T2 hWB (finProdFinEquiv.symm x.1).1 (finProdFinEquiv.symm x.1).2 h x.2)

def Sg (hWB : W * B ≤ M) (a : Fin M) (b : Fin B) (j : Fin W) : PKFormula (Fin M × Fin W) :=
  or ((List.finRange W).map fun h => T2 hWB a b h j)

structure Hy (N W : ℕ) : Prop where
  four : 4 ≤ N
  hW : 3 * W + 4 ≤ N

variable (hWB : W * B ≤ M)

theorem le3 (H : Hy N W) {a : ℕ} (h : a ≤ N * N) : a ≤ N ^ 3 := by
  have := H.four
  refine h.trans ?_
  rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem sm (H : Hy N W) {V : Type} {φ : PKFormula V} (h : size φ ≤ N) (d : depth φ ≤ 2) :
    Sml N φ := ⟨le3 H (h.trans (Nat.le_mul_self N)), d⟩

theorem cd (H : Hy N W) {V : Type} {Γ : Cedent V} (h : Γ.length ≤ N) (s : ∀ x ∈ Γ, Sml N x) :
    Cd N Γ := ⟨le3 H (h.trans (Nat.le_mul_self N)), s⟩

theorem sp (H : Hy N W) {V : Type} (v : V) : Sml N (pos v) :=
  sm H (by have := H.four; simp [size]; omega) (by simp [depth])
theorem sn (H : Hy N W) {V : Type} (v : V) : Sml N (neg v) :=
  sm H (by have := H.four; simp [size]; omega) (by simp [depth])

theorem sT2 (H : Hy N W) (a : Fin M) (b : Fin B) (h j : Fin W) : Sml N (T2 hWB a b h j) :=
  sm H (by have := H.four; simp [T2, size]; omega) (by simp [T2, depth])

theorem dual_T2 (a : Fin M) (b : Fin B) (h j : Fin W) :
    dual (T2 hWB a b h j) = or [neg (a, h), neg (pr hWB h b, j)] := by
  simp [T2, dual]

theorem size_Sg (a : Fin M) (b : Fin B) (j : Fin W) : size (Sg hWB a b j) = 3 * W + 1 := by
  unfold Sg
  rw [size_or]
  have : ((List.finRange W).map fun h => T2 hWB a b h j).map size =
      (List.finRange W).map fun _ => 3 := by
    rw [List.map_map]
    exact List.map_congr_left fun h _ => by simp [T2, size]
  rw [this]
  simp [Nat.mul_comm]

theorem depth_Sg (a : Fin M) (b : Fin B) (j : Fin W) : depth (Sg hWB a b j) ≤ 2 := by
  refine depth_or_le _ 1 ?_
  intro x hx
  obtain ⟨h, _, rfl⟩ := List.mem_map.1 hx
  simp [T2, depth]

theorem sSg (H : Hy N W) (a : Fin M) (b : Fin B) (j : Fin W) : Sml N (Sg hWB a b j) :=
  sm H (by rw [size_Sg]; have := H.hW; omega) (depth_Sg hWB a b j)

theorem size_andneg (H : Hy N W) {V : Type} (f : Fin W → V) :
    Sml N (and ((List.finRange W).map fun h => (neg (f h) : PKFormula V))) := by
  refine sm H ?_ ?_
  · rw [size_and]
    have : ((List.finRange W).map fun h => (neg (f h) : PKFormula V)).map size =
        (List.finRange W).map fun _ => 1 := by
      rw [List.map_map]
      exact List.map_congr_left fun h _ => by simp [size]
    rw [this]; have := H.hW; simp; omega
  · have := depth_and_le ((List.finRange W).map fun h => (neg (f h) : PKFormula V)) 0 (by
      intro x hx; obtain ⟨h, _, rfl⟩ := List.mem_map.1 hx; simp [depth])
    omega

theorem sOrPos (H : Hy N W) {V : Type} (f : Fin W → V) :
    Cd N ((List.finRange W).map fun h => (pos (f h) : PKFormula V)) := by
  refine cd H (by have := H.hW; simp; omega) ?_
  intro x hx; obtain ⟨h, _, rfl⟩ := List.mem_map.1 hx; exact sp H _

/-- cut a totality axiom `⋁_h p_{a,h}` against `¬p_{a,h}, Γ` for every `h`. -/
theorem cutTot (H : Hy N W) (a : Fin M) (Γ : Cedent (Fin M × Fin W)) (hΓ : Γ.length + W + 2 ≤ N)
    (sΓ : ∀ x ∈ Γ, Sml N x) {k : ℕ} (hk : 8 ≤ k)
    (h : ∀ h : Fin W, Dv (phpCNF M W) N (neg (a, h) :: Γ) k) :
    Dv (phpCNF M W) N Γ (k + 4) := by
  have h4 := H.four
  let vs : List (PKFormula (Fin M × Fin W)) := (List.finRange W).map fun h => neg (a, h)
  have sA : Sml N (and vs) := size_andneg H fun h => (a, h)
  have evs : vs.map dual = (List.finRange W).map fun h => (pos (a, h) : PKFormula (Fin M × Fin W)) := by
    simp only [vs, List.map_map]
    exact List.map_congr_left fun x _ => dual_neg _
  have cΓ : Cd N Γ := cd H (by omega) sΓ
  have a1 : Dv (phpCNF M W) N (and vs :: Γ) (k + 2) := by
    refine Dv.andI h4 ?_ hk (by simp [vs]; omega)
      (cd H (by simp; omega) (by
        simp only [List.forall_mem_cons]; exact ⟨sA, sΓ⟩))
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    exact h c
  have a2 : Dv (phpCNF M W) N (Γ ++ vs.map dual) (k + 2) := by
    have ax : (List.finRange W).map (fun h => (pos (a, h) : PKFormula (Fin M × Fin W))) ∈
        phpCNF M W := Or.inl ⟨a, rfl⟩
    have e : Dv (phpCNF M W) N ((List.finRange W).map fun h => pos (a, h)) 8 :=
      Dv.hyp h4 ax (sOrPos H _)
    rw [evs]
    refine (e.weak h4 (le_refl _) (fun x hx => List.mem_append_right _ hx)
      (cd H (by simp; omega) ?_)).mono h4 (by omega)
    intro x hx
    rcases List.mem_append.1 hx with h' | h'
    · exact sΓ x h'
    · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h'; exact sp H _
  exact (Dv.cutAnd h4 a1 a2 (by omega) cΓ).mono h4 (by omega)

/-- the substituted totality axiom. -/
theorem tot (H : Hy N W) (a : Fin M) (b : Fin B) :
    Dv (phpCNF M W) N ((List.finRange W).map fun j => Sg hWB a b j) 24 := by
  have h4 := H.four
  have hW := H.hW
  set Ss := (List.finRange W).map fun j => Sg hWB a b j with hSs
  have lSs : Ss.length = W := by simp [hSs]
  have sSs : ∀ x ∈ Ss, Sml N x := by
    intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx; exact sSg hWB H a b j
  refine (cutTot H a Ss (by omega) sSs (k := 18) (by omega) ?_).mono h4 (by omega)
  intro h
  have := h.pos
  set u := pr hWB h b with hu
  have step : ∀ j : Fin W, Dv (phpCNF M W) N (neg (u, j) :: neg (a, h) :: Ss) 14 := by
    intro j
    have sT := sT2 hWB H a b h j
    have c3 : Cd N [pos (a, h), neg (a, h), neg (u, j)] := cd H (by simp; omega) (by
      simp only [List.forall_mem_cons]; exact ⟨sp H _, sn H _, sn H _, by simp⟩)
    have c3' : Cd N [pos (u, j), neg (a, h), neg (u, j)] := cd H (by simp; omega) (by
      simp only [List.forall_mem_cons]; exact ⟨sp H _, sn H _, sn H _, by simp⟩)
    have h1 : Dv (phpCNF M W) N [pos (a, h), neg (a, h), neg (u, j)] 9 :=
      (Dv.lem h4 (a, h) (cd H (by simp; omega) (by
        simp only [List.forall_mem_cons]; exact ⟨sp H _, sn H _, by simp⟩))).weak h4 (le_refl _)
        (by simp) c3
    have h2 : Dv (phpCNF M W) N [pos (u, j), neg (a, h), neg (u, j)] 9 :=
      (Dv.lem h4 (u, j) (cd H (by simp; omega) (by
        simp only [List.forall_mem_cons]; exact ⟨sp H _, sn H _, by simp⟩))).weak h4 (le_refl _)
        (by simp) c3'
    have h3 : Dv (phpCNF M W) N [T2 hWB a b h j, neg (a, h), neg (u, j)] 11 := by
      refine Dv.andI h4 (k := 9) ?_ (by omega) (by simp; omega)
        (cd H (by simp; omega) (by
          simp only [List.forall_mem_cons]; exact ⟨sT, sn H _, sn H _, by simp⟩))
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h1
      · exact h2
    have sBig : ∀ x ∈ (List.finRange W).map (fun h => T2 hWB a b h j), Sml N x := by
      intro x hx; obtain ⟨h', _, rfl⟩ := List.mem_map.1 hx; exact sT2 hWB H a b h' j
    have h4' : Dv (phpCNF M W) N ([neg (a, h), neg (u, j)] ++
        (List.finRange W).map fun h => T2 hWB a b h j) 12 := by
      refine h3.weak h4 (by omega) ?_ (cd H (by simp; omega) (by
        intro x hx
        rcases List.mem_append.1 hx with h' | h'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
          rcases h' with rfl | rfl <;> exact sn H _
        · exact sBig x h'))
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h'
      · exact List.mem_append_right _ (List.mem_map.2 ⟨h, List.mem_finRange _, rfl⟩)
      · exact List.mem_append_left _ h'
    have h5 : Dv (phpCNF M W) N (Sg hWB a b j :: [neg (a, h), neg (u, j)]) 13 :=
      h4'.orI h4 (by omega) (cd H (by simp; omega) (by
        simp only [List.forall_mem_cons]; exact ⟨sSg hWB H a b j, sn H _, sn H _, by simp⟩))
    refine h5.weak h4 (by omega) ?_ (cd H (by simp [lSs]; omega) (by
      simp only [List.forall_mem_cons]; exact ⟨sn H _, sn H _, sSs⟩))
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩))
    · exact List.mem_cons_of_mem _ (List.mem_cons_self)
    · exact List.mem_cons_self
  have sΓ' : ∀ x ∈ neg (a, h) :: Ss, Sml N x := by
    simp only [List.forall_mem_cons]; exact ⟨sn H _, sSs⟩
  exact (cutTot H u (neg (a, h) :: Ss) (by simp [lSs]; omega) sΓ' (k := 14) (by omega) step).mono
    h4 (le_refl 18)

/-- the substituted injectivity axiom. -/
theorem inje (H : Hy N W) (a a' : Fin M) (b b' : Fin B) (j : Fin W) (hne : (a, b) ≠ (a', b')) :
    Dv (phpCNF M W) N [dual (Sg hWB a b j), dual (Sg hWB a' b' j)] 20 := by
  have h4 := H.four
  have hW := H.hW
  have e : ∀ (a : Fin M) (b : Fin B), dual (Sg hWB a b j) =
      and ((List.finRange W).map fun h => dual (T2 hWB a b h j)) := by
    intro a b
    unfold Sg
    rw [dual_or, List.map_map]; rfl
  have sA : ∀ (a : Fin M) (b : Fin B), Sml N (dual (Sg hWB a b j)) := fun a b => by
    have := sSg hWB H a b j
    exact ⟨by rw [size_dual]; exact this.1, by rw [depth_dual]; exact this.2⟩
  have sD : ∀ (a : Fin M) (b : Fin B) (h : Fin W), Sml N (dual (T2 hWB a b h j)) := fun a b h => by
    have := sT2 hWB H a b h j
    exact ⟨by rw [size_dual]; exact this.1, by rw [depth_dual]; exact this.2⟩
  have c2 : ∀ x y : PKFormula (Fin M × Fin W), Sml N x → Sml N y → Cd N [x, y] := fun x y hx hy =>
    cd H (by simp; omega) (by simp only [List.forall_mem_cons]; exact ⟨hx, hy, by simp⟩)
  have base : ∀ h h' : Fin W, Dv (phpCNF M W) N
      [dual (T2 hWB a b h j), dual (T2 hWB a' b' h' j)] 13 := by
    intro h h'
    have := h.pos
    have s1 := sD a b h
    have s2 := sD a' b' h'
    rw [dual_T2] at s1 s2 ⊢
    rw [dual_T2]
    set u := pr hWB h b with hu
    set u' := pr hWB h' b' with hu'
    obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y : Fin M × Fin W,
        Dv (phpCNF M W) N [neg x, neg y] 8 ∧
        (neg x : PKFormula (Fin M × Fin W)) ∈ [neg (a, h), neg (u, j)] ∧
        (neg y : PKFormula (Fin M × Fin W)) ∈ [neg (a', h'), neg (u', j)] := by
      by_cases huu : u = u'
      · obtain ⟨hh, hbb⟩ := pr_inj hWB huu
        have haa : a ≠ a' := fun ha => hne (by rw [ha, hbb])
        refine ⟨(a, h), (a', h), ?_, by simp, by simp [hh]⟩
        exact Dv.hyp h4 (Or.inr ⟨a, a', h, haa, rfl⟩) (c2 _ _ (sn H _) (sn H _))
      · refine ⟨(u, j), (u', j), ?_, by simp, by simp⟩
        exact Dv.hyp h4 (Or.inr ⟨u, u', j, huu, rfl⟩) (c2 _ _ (sn H _) (sn H _))
    have w1 : Dv (phpCNF M W) N
        ([or [neg (a', h'), neg (u', j)]] ++ [neg (a, h), neg (u, j)] ++
          [neg (a', h'), neg (u', j)]) 9 := by
      refine hxy.weak h4 (le_refl _) ?_ (cd H (by simp; omega) (by
        simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
        exact ⟨s2, sn H _, sn H _, sn H _, sn H _, by simp⟩))
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_right _ hx)
      · exact List.mem_append_right _ hy
    have w2 : Dv (phpCNF M W) N (or [neg (a', h'), neg (u', j)] ::
        ([or [neg (a', h'), neg (u', j)]] ++ [neg (a, h), neg (u, j)])) 10 :=
      w1.orI h4 (by omega) (cd H (by simp; omega) (by
        simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
        exact ⟨s2, s2, sn H _, sn H _, by simp⟩))
    have w3 : Dv (phpCNF M W) N ([or [neg (a', h'), neg (u', j)]] ++
        [neg (a, h), neg (u, j)]) 11 := by
      refine w2.weak h4 (by omega) ?_ (cd H (by simp; omega) (by
        simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
        exact ⟨s2, sn H _, sn H _, by simp⟩))
      intro z hz
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      tauto
    have w4 : Dv (phpCNF M W) N (or [neg (a, h), neg (u, j)] ::
        [or [neg (a', h'), neg (u', j)]]) 12 :=
      w3.orI h4 (by omega) (c2 _ _ s1 s2)
    exact w4.mono h4 (by omega)
  have := j.pos
  have mid : ∀ h : Fin W, Dv (phpCNF M W) N
      [dual (Sg hWB a' b' j), dual (T2 hWB a b h j)] 16 := by
    intro h
    have s' := sA a' b'
    rw [e] at s' ⊢
    refine Dv.andI h4 (k := 14) ?_ (by omega) (by simp; omega) (c2 _ _ s' (sD a b h))
    intro x hx
    obtain ⟨h', _, rfl⟩ := List.mem_map.1 hx
    refine (base h h').weak h4 (by omega) ?_ (c2 _ _ (sD _ _ _) (sD _ _ _))
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    tauto
  have s0 := sA a b
  have s' := sA a' b'
  rw [e a b] at s0 ⊢
  refine (Dv.andI h4 (k := 17) ?_ (by omega) (by simp; omega) (c2 _ _ s0 s')).mono h4 (by omega)
  intro x hx
  obtain ⟨h, _, rfl⟩ := List.mem_map.1 hx
  refine ((mid h).weak h4 (by omega) ?_ (c2 _ _ (sD a b h) s')).mono h4 (by omega)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  tauto

end RefWPHP.Dev.Amp
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Core
open PKFormula RefWPHP.Supplement Filter RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form
  RefWPHP.Dev.Gadget RefWPHP.Dev.Calc RefWPHP.Dev.Amp

/-- One amplification step: refute `PHP^M_W` from a refutation of `PHP^{M·B}_W`. -/
theorem amp_step : ∃ c : ℕ, ∀ (M W B d T : ℕ), W * B ≤ M →
    (∃ ρ : List (Cedent (Fin (M * B) × Fin W)), IsPKRefutation d (phpCNF (M * B) W) ρ ∧
      derivSize ρ ≤ T) →
    ∃ ρ' : List (Cedent (Fin M × Fin W)), IsPKRefutation (d + 2) (phpCNF M W) ρ' ∧
      derivSize ρ' ≤ (M * B + 3 * W + 4) ^ 27 + T * (M * B + 3 * W + 6) ^ c := by
  obtain ⟨c0, h39⟩ := RefWPHP.eq_3_39
  refine ⟨c0, ?_⟩
  intro M W B d T hWB href
  set N := M * B + 3 * W + 4 with hN
  have H : Hy N W := ⟨by omega, by omega⟩
  have h4 := H.four
  have hdep : ∀ x, depth (sg hWB x) ≤ 2 := fun x => depth_Sg hWB _ _ _
  have hsz : ∀ x, size (sg hWB x) ≤ N := by
    intro x
    have e : size (sg hWB x) = 3 * W + 1 := size_Sg hWB _ _ _
    omega
  -- the list of substituted axioms
  let l1 : List (Cedent (Fin M × Fin W)) := (List.finRange (M * B)).map fun x =>
    ((List.finRange W).map fun j => (pos (x, j) : PKFormula (Fin (M * B) × Fin W))).map
      (subst (sg hWB))
  let l2 : List (Cedent (Fin M × Fin W)) :=
    ((((List.finRange (M * B)).product ((List.finRange (M * B)).product (List.finRange W))).filter
      fun t => decide (t.1 ≠ t.2.1)).map fun t =>
      ([neg (t.1, t.2.2), neg (t.2.1, t.2.2)] : Cedent (Fin (M * B) × Fin W)).map
        (subst (sg hWB)))
  have h1 : ∀ Γ ∈ l1 ++ l2, Dv (phpCNF M W) N Γ 24 := by
    intro Γ hΓ
    rcases List.mem_append.1 hΓ with h | h
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
      have e : ((List.finRange W).map fun j =>
          (pos (x, j) : PKFormula (Fin (M * B) × Fin W))).map (subst (sg hWB)) =
          (List.finRange W).map fun j =>
            Sg hWB (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 j := by
        rw [List.map_map]
        exact List.map_congr_left fun j _ => subst_pos _ _
      rw [e]
      exact tot hWB H _ _
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      have hne : t.1 ≠ t.2.1 := by simpa using (List.mem_filter.1 ht).2
      simp only [List.map_cons, List.map_nil, subst_neg]
      refine (inje hWB H _ _ _ _ t.2.2 ?_).mono h4 (by omega)
      intro e
      apply hne
      exact finProdFinEquiv.symm.injective e
  obtain ⟨ρ, hρ, hm, hs⟩ := Dv.collect h4 (l1 ++ l2) h1
  have hlen : (l1 ++ l2).length ≤ N ^ 3 := by
    have a1 : l1.length = M * B := by simp [l1]
    have a2 : l2.length ≤ M * B * (M * B * W) := by
      simp only [l2, List.length_map]
      refine (List.length_filter_le _ _).trans (le_of_eq ?_)
      simp [List.product, List.length_flatMap]
    have b1 : M * B + 1 ≤ N := by omega
    have b2 : W ≤ N := by omega
    have b3 : M * B ≤ N := by omega
    have : M * B * (M * B * W) ≤ M * B * (N * N) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul b3 b2)
    have : (M * B + 1) * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right _ b1
    have e : N * (N * N) = N ^ 3 := by ring
    have hNN : M * B ≤ N * N := b3.trans (Nat.le_mul_self N)
    rw [List.length_append, a1]
    have e2 : (M * B + 1) * (N * N) = M * B * (N * N) + N * N := by ring
    omega
  have hρs : derivSize ρ ≤ N ^ 27 := by
    refine hs.trans ?_
    refine (Nat.mul_le_mul_right _ hlen).trans (le_of_eq ?_)
    rw [← pow_add]
  have := h39 (phpCNF (M * B) W) (phpCNF M W) (sg hWB) d N T (N ^ 27) hdep hsz href
    ⟨ρ, isPK_depth_mono hρ (by omega), by
      intro Γ hΓ
      apply hm
      rcases hΓ with ⟨x, rfl⟩ | ⟨x, y, j, hne, rfl⟩
      · exact List.mem_append_left _ (List.mem_map.2 ⟨x, List.mem_finRange _, rfl⟩)
      · refine List.mem_append_right _ (List.mem_map.2 ⟨(x, y, j), ?_, rfl⟩)
        refine List.mem_filter.2 ⟨?_, by simpa using hne⟩
        exact List.mem_product.2 ⟨List.mem_finRange _,
          List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩⟩, hρs⟩
  obtain ⟨ρ', r1, r2⟩ := this
  refine ⟨ρ', r1, r2.trans (le_of_eq ?_)⟩
  congr 2

/-- Iterating: from `PHP^{W^{2^t+1}}_W` down to `PHP^{W^2}_W`. -/
theorem amp_iter : ∀ t a : ℕ, ∃ a' : ℕ, ∀ W d : ℕ, 4 ≤ W →
    (∃ ρ : List (Cedent (Fin (W ^ (2 ^ t + 1)) × Fin W)),
      IsPKRefutation d (phpCNF (W ^ (2 ^ t + 1)) W) ρ ∧ derivSize ρ ≤ W ^ a) →
    ∃ ρ' : List (Cedent (Fin (W ^ 2) × Fin W)),
      IsPKRefutation (d + 2 * t) (phpCNF (W ^ 2) W) ρ' ∧ derivSize ρ' ≤ W ^ a' := by
  obtain ⟨c, hstep⟩ := amp_step
  intro t
  induction t with
  | zero =>
    intro a
    refine ⟨a, fun W d _ h => ?_⟩
    simpa using h
  | succ t ih =>
    intro a
    set e := 2 ^ (t + 1) + 1 with he
    obtain ⟨a', ha'⟩ := ih ((e + 2) * 27 + (a + (e + 2) * c) + 1)
    refine ⟨a', fun W d hW h => ?_⟩
    have hMB : W ^ (2 ^ t + 1) * W ^ (2 ^ t) = W ^ e := by
      rw [← pow_add, he]; congr 1; rw [pow_succ]; omega
    have hWB : W * W ^ (2 ^ t) ≤ W ^ (2 ^ t + 1) := by
      rw [pow_succ']
    have h' : ∃ ρ : List (Cedent (Fin (W ^ (2 ^ t + 1) * W ^ (2 ^ t)) × Fin W)),
        IsPKRefutation d (phpCNF (W ^ (2 ^ t + 1) * W ^ (2 ^ t)) W) ρ ∧ derivSize ρ ≤ W ^ a := by
      rw [hMB]; exact h
    obtain ⟨ρ', r1, r2⟩ := hstep (W ^ (2 ^ t + 1)) W (W ^ (2 ^ t)) d (W ^ a) hWB h'
    have := ha' W (d + 2) hW ⟨ρ', r1, ?_⟩
    · have ed : d + 2 + 2 * t = d + 2 * (t + 1) := by omega
      rwa [ed] at this
    refine r2.trans ?_
    rw [hMB]
    have h2e : 2 ≤ e := by
      have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
      omega
    have hWe : W ≤ W ^ e := by
      calc W = W ^ 1 := (pow_one W).symm
        _ ≤ W ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    have hW2 : 16 ≤ W ^ 2 := by
      have : 4 * 4 ≤ W * W := Nat.mul_le_mul hW hW
      rw [pow_two]; omega
    have key : W ^ e + 3 * W + 6 ≤ W ^ (e + 2) := by
      have : W ^ (e + 2) = W ^ e * W ^ 2 := pow_add _ _ _
      have h16 : W ^ e * 16 ≤ W ^ e * W ^ 2 := Nat.mul_le_mul_left _ hW2
      omega
    have t1 : (W ^ e + 3 * W + 4) ^ 27 ≤ W ^ ((e + 2) * 27) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have t2 : W ^ a * (W ^ e + 3 * W + 6) ^ c ≤ W ^ (a + (e + 2) * c) := by
      rw [pow_add W _ (_ * c), pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left key _)
    have u1 : W ^ ((e + 2) * 27) ≤ W ^ ((e + 2) * 27 + (a + (e + 2) * c)) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have u2 : W ^ (a + (e + 2) * c) ≤ W ^ ((e + 2) * 27 + (a + (e + 2) * c)) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    have u3 : 2 * W ^ ((e + 2) * 27 + (a + (e + 2) * c)) ≤
        W ^ ((e + 2) * 27 + (a + (e + 2) * c) + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- The core hardness statement. -/
theorem core (hWPHP : WPHPHypothesis) (d K : ℕ) : ∃ W₀ : ℕ, ∀ W, W₀ ≤ W →
    ∀ (n m : ℕ) (φ : Fin m → Finset (Lit n)) (D s : ℕ)
      (_π : LayeredRef φ (W ^ (2 ^ K + 1)) D),
      s / D = W → D ≤ s → s < W ^ (2 ^ K + 1) → n ≤ W ^ K → m ≤ W ^ K → s ≤ W ^ K →
      ∀ ρ : List (Cedent (RefVar n m s)), IsPKRefutation d (refCNF φ s) ρ → W ^ K < derivSize ρ := by
  obtain ⟨c, h32⟩ := RefWPHP.theorem_3_2
  obtain ⟨a', hit⟩ := amp_iter K (K + (2 ^ K + 4) * c)
  obtain ⟨f, hf, n₀, hn₀⟩ := hWPHP (d + 2 + 2 * K)
  have hev : ∀ᶠ W : ℕ in atTop, (a' : ℝ) + 1 ≤ f W := hf.eventually_ge_atTop _
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hev
  refine ⟨max (max n₀ n₁) 4, ?_⟩
  intro W hW n m φ D s π hsD hDs hsL hn hm hs ρ hρ
  have hW4 : 4 ≤ W := le_trans (le_max_right _ _) hW
  have hWn0 : n₀ ≤ W := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW
  have hWn1 : n₁ ≤ W := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW
  by_contra hcon
  push Not at hcon
  obtain ⟨ρ', r1, r2⟩ := h32 φ π d s (W ^ K) hDs hsL ⟨ρ, hρ, hcon⟩
  have hsize : derivSize ρ' ≤ W ^ (K + (2 ^ K + 4) * c) := by
    refine r2.trans ?_
    rw [pow_add W _ (_ * c), pow_mul]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    have hDK : D ≤ W ^ K := hDs.trans hs
    have hKe : K ≤ 2 ^ K + 1 := by
      have := Nat.lt_two_pow_self (n := K); omega
    have hKL : W ^ K ≤ W ^ (2 ^ K + 1) := Nat.pow_le_pow_right (by omega) hKe
    have h1 : 1 ≤ W ^ (2 ^ K + 1) := Nat.one_le_pow _ _ (by omega)
    have e : W ^ (2 ^ K + 4) = W ^ (2 ^ K + 1) * W ^ 3 := by rw [← pow_add]
    have h64 : 64 ≤ W ^ 3 := by
      calc 64 = 4 ^ 3 := by norm_num
        _ ≤ W ^ 3 := Nat.pow_le_pow_left hW4 3
    have : W ^ (2 ^ K + 1) * 64 ≤ W ^ (2 ^ K + 1) * W ^ 3 := Nat.mul_le_mul_left _ h64
    omega
  subst hsD
  obtain ⟨ρ'', q1, q2⟩ := hit (s / D) (d + 2) hW4 ⟨ρ', r1, hsize⟩
  have h5 := hn₀ (s / D) hWn0 ρ'' q1
  have h6 := hn₁ (s / D) hWn1
  have h7 : ((s / D : ℕ) : ℝ) ^ ((a' : ℝ) + 1) ≤ ((s / D : ℕ) : ℝ) ^ f (s / D) := by
    refine Real.rpow_le_rpow_of_exponent_le ?_ h6
    exact_mod_cast (le_trans (by omega) hW4 : 1 ≤ s / D)
  have h8 : ((s / D : ℕ) : ℝ) ^ ((a' : ℝ) + 1) = ((s / D : ℕ) : ℝ) ^ (a' + 1) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  have h9 : ((s / D) ^ (a' + 1) : ℕ) ≤ derivSize ρ'' := by
    have := (h8 ▸ h7).trans h5
    exact_mod_cast this
  have h10 : (s / D) ^ a' < (s / D) ^ (a' + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

end RefWPHP.Dev.Core
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Layer
open RefWPHP RefWPHP.Supplement

/-- The decision-tree refutation of an unsatisfiable CNF, layered. -/
theorem tree {n m : ℕ} (φ : Fin m → Finset (Lit n)) (hU : Unsat φ) (hn : 1 ≤ n) (L : ℕ)
    (hL : 2 ^ n ≤ L) : Nonempty (LayeredRef φ L n) := by
  classical
  have h2 : 2 ≤ L := le_trans (by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn) hL
  have hA : ∀ C : ℕ, ∃ A : Fin m, ∀ ℓ ∈ φ A, (Nat.testBit C ℓ.1.val) ≠ ℓ.2 :=
    fun C => hU fun i => Nat.testBit C i.val
  choose ax hax using hA
  let cl : ℕ → ℕ → Finset (Lit n) := fun k C =>
    (Finset.univ.filter fun i : Fin n => i.val < k + 1).image fun i => (i, !Nat.testBit C i.val)
  have mem_cl : ∀ k C (x : Lit n), x ∈ cl k C ↔ x.1.val < k + 1 ∧ x.2 = !Nat.testBit C x.1.val := by
    intro k C x
    simp only [cl, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨x.1, h1, by rw [← h2]⟩
  let st : Fin n → Fin L → RStep n m L := fun k C =>
    if h : k.val + 1 < n then
      if h' : C.val + 2 ^ (k.val + 1) < L then
        RStep.res ⟨k.val + 1, h⟩ C ⟨C.val + 2 ^ (k.val + 1), h'⟩
      else RStep.res ⟨0, hn⟩ C C
    else RStep.ax (ax C.val)
  have child : ∀ (k : ℕ) (C : ℕ), k + 1 < n → C < 2 ^ (k + 1) →
      C + 2 ^ (k + 1) < 2 ^ (k + 2) ∧ C + 2 ^ (k + 1) < L := by
    intro k C hk hC
    have e : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    have : 2 ^ (k + 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨{
    used := fun k C => decide (C.val < 2 ^ (k.val + 1))
    clause := fun k C => cl k.val C.val
    step := st
    rootPivot := ⟨0, hn⟩
    rootLeft := ⟨0, by omega⟩
    rootRight := ⟨1, by omega⟩
    pos_depth := hn
    ax_ok := ?_
    res_ok := ?_
    root_ok := ?_ }⟩
  · intro k C A hu hs x hx
    have hu' : C.val < 2 ^ (k.val + 1) := by simpa using hu
    simp only [st] at hs
    split_ifs at hs with h h'
    simp only [RStep.ax.injEq] at hs
    subst hs
    rw [mem_cl]
    have hk : k.val + 1 = n := by have := k.isLt; omega
    refine ⟨by have := x.1.isLt; omega, ?_⟩
    have := hax C.val x hx
    revert this
    cases x.2 <;> cases Nat.testBit C.val x.1.val <;> simp
  · intro k C i l r hu hs
    have hu' : C.val < 2 ^ (k.val + 1) := by simpa using hu
    simp only [st] at hs
    split_ifs at hs with h h'
    swap
    · exact absurd (child k.val C.val h hu').2 h'
    simp only [RStep.res.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    have hc := child k.val C.val h hu'
    refine ⟨h, ?_, ?_, ?_⟩
    · simp only [decide_eq_true_eq]
      have : 2 ^ (k.val + 1) ≤ 2 ^ (k.val + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · simpa using hc.1
    · intro x hx
      rw [mem_cl]
      have tb : ∀ j, j < k.val + 1 →
          Nat.testBit (C.val + 2 ^ (k.val + 1)) j = Nat.testBit C.val j := by
        intro j hj
        rw [Nat.add_comm]
        exact Nat.testBit_two_pow_add_gt hj C.val
      have tk : Nat.testBit C.val (k.val + 1) = false := Nat.testBit_lt_two_pow hu'
      have tk' : Nat.testBit (C.val + 2 ^ (k.val + 1)) (k.val + 1) = true := by
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, tk]; rfl
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
        rw [mem_cl] at hx
        simp only at hx
        have : x.1.val ≠ k.val + 1 := by
          intro e
          apply hne
          have hx2 : x.2 = true := by rw [hx.2, e, tk]; rfl
          exact Prod.ext (Fin.ext e) hx2
        exact ⟨by omega, hx.2⟩
      · obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
        rw [mem_cl] at hx
        simp only at hx
        have : x.1.val ≠ k.val + 1 := by
          intro e
          apply hne
          have hx2 : x.2 = false := by rw [hx.2, e, tk']; rfl
          exact Prod.ext (Fin.ext e) hx2
        have hlt : x.1.val < k.val + 1 := by omega
        refine ⟨hlt, ?_⟩
        rw [hx.2, tb _ hlt]
  · refine ⟨by simp, by simp, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have key : ∀ (C : ℕ), x ∈ cl 0 C → x.1 = ⟨0, hn⟩ ∧ x.2 = !Nat.testBit C 0 := by
      intro C h
      rw [mem_cl] at h
      have e : x.1.val = 0 := by omega
      exact ⟨Fin.ext e, by rw [h.2, e]⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
      obtain ⟨a, b⟩ := key 0 hx
      exact hne (Prod.ext a (by simpa using b))
    · obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
      obtain ⟨a, b⟩ := key 1 hx
      exact hne (Prod.ext a (by simpa using b))

def Taut {n : ℕ} (C : Finset (Lit n)) : Prop := ∃ i, (i, true) ∈ C ∧ (i, false) ∈ C

theorem not_taut_sub {n : ℕ} {C D : Finset (Lit n)} (h : C ⊆ D) (hD : ¬ Taut D) : ¬ Taut C :=
  fun ⟨i, a, b⟩ => hD ⟨i, h a, h b⟩

/-- A Resolution refutation of small depth, layered. -/
theorem ofRes {n m : ℕ} (φ : Fin m → Finset (Lit n)) (π : ResRefutation φ) (D0 : ℕ)
    (hd : π.DepthAtMost D0) (hn : 1 ≤ n) (hne : ∀ A, φ A ≠ ∅) (L : ℕ) (hL : π.length ≤ L) :
    1 ≤ D0 ∧ Nonempty (LayeredRef φ L D0) := by
  classical
  obtain ⟨h, hh, hlast⟩ := hd
  set len := π.lines.length with hlen
  have hLl : len ≤ L := hL
  let cl : ℕ → Finset (Lit n) := fun t => ((π.lines[t]?).map Prod.fst).getD ∅
  have cl_of : ∀ t (ht : t < len), cl t = (π.lines[t]'ht).1 := by
    intro t ht
    simp only [cl]
    rw [List.getElem?_eq_getElem ht]; rfl
  have of_map : ∀ t (E : Finset (Lit n)), (π.lines[t]?).map Prod.fst = some E → cl t = E := by
    intro t E e; simp only [cl, e]; rfl
  -- the root resolution
  have root : ∀ t, t < len → cl t = ∅ → h t ≤ D0 → ∃ (i : Fin n) (j k : ℕ), j < len ∧ k < len ∧
      h j + 1 ≤ D0 ∧ h k + 1 ≤ D0 ∧ (cl j).erase (i, true) ∪ (cl k).erase (i, false) = ∅ ∧
      ¬ Taut (cl j) ∧ ¬ Taut (cl k) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht hc hD
      have hv := π.valid t ht
      have hp := hh t ht
      rw [← cl_of t ht, hc] at hv
      cases hj : (π.lines[t]'ht).2 with
      | ax A => rw [hj] at hv; exact absurd hv.symm (hne A)
      | lem i =>
        rw [hj] at hv
        have := congrArg (fun s => (i, true) ∈ s) hv
        simp [ResLineOK] at this
      | weak j =>
        rw [hj] at hv hp
        obtain ⟨hjt, E, hE, hsub⟩ := hv
        have e : cl j = ∅ := by
          rw [of_map j E hE]; exact Finset.subset_empty.1 hsub
        have := hp j (by simp [ResJust.premises])
        exact ih j hjt (by omega) e (by omega)
      | res i j k =>
        rw [hj] at hv hp
        obtain ⟨hjt, hkt, Dj, Dk, hDj, hDk, hij, hik, he⟩ := hv
        have h1 := hp j (by simp [ResJust.premises])
        have h2 := hp k (by simp [ResJust.premises])
        have e1 := of_map j Dj hDj
        have e2 := of_map k Dk hDk
        have u : Dj.erase (i, true) = ∅ ∧ Dk.erase (i, false) = ∅ :=
          Finset.union_eq_empty.1 he.symm
        have nt : ∀ (E : Finset (Lit n)) (b : Bool), E.erase (i, b) = ∅ → ¬ Taut E := by
          intro E b hE ⟨v, a1, a2⟩
          have : ∀ x ∈ E, x = (i, b) := by
            intro x hx
            by_contra hxe
            have : x ∈ E.erase (i, b) := Finset.mem_erase.2 ⟨hxe, hx⟩
            rw [hE] at this
            simp at this
          have q1 := this _ a1
          have q2 := this _ a2
          rw [← q2] at q1
          simp at q1
        refine ⟨i, j, k, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
        · rw [e1, e2]; exact he.symm
        · rw [e1]; exact nt _ _ u.1
        · rw [e2]; exact nt _ _ u.2
  have hlast' : cl (len - 1) = ∅ ∧ 0 < len := by
    have := π.last
    rw [List.getLast?_eq_getElem?] at this
    refine ⟨of_map _ _ this, ?_⟩
    rcases Nat.eq_zero_or_pos len with h0 | h0
    · have e : π.lines = [] := List.length_eq_zero_iff.1 (by omega)
      rw [e] at this
      simp at this
    · exact h0
  obtain ⟨i0, j0, k0, hj0, hk0, dj, dk, hroot, tj, tk⟩ :=
    root (len - 1) (by omega) hlast'.1 hlast
  have hD0 : 0 < D0 := by omega
  refine ⟨hD0, ?_⟩
  let i1 : Fin n := ⟨0, hn⟩
  let sl : ℕ → Fin L → Fin L := fun j d => if hj : j < L then ⟨j, hj⟩ else d
  let st : Fin L → RStep n m L := fun C =>
    if hC : C.val < len then
      match (π.lines[C.val]'hC).2 with
      | .ax A => RStep.ax A
      | .lem _ => RStep.res i1 C C
      | .weak j => RStep.res i1 (sl j C) (sl j C)
      | .res i j k =>
        if Taut (cl j) then RStep.res i1 (sl k C) (sl k C)
        else if Taut (cl k) then RStep.res i1 (sl j C) (sl j C)
        else RStep.res i (sl j C) (sl k C)
    else RStep.res i1 C C
  let us : Fin D0 → Fin L → Bool := fun k C =>
    decide (C.val < len ∧ ¬ Taut (cl C.val) ∧ h C.val + k.val + 1 ≤ D0)
  refine ⟨{
    used := us
    clause := fun _ C => cl C.val
    step := fun _ C => st C
    rootPivot := i0
    rootLeft := ⟨j0, by omega⟩
    rootRight := ⟨k0, by omega⟩
    pos_depth := hD0
    ax_ok := ?_
    res_ok := ?_
    root_ok := ?_ }⟩
  · intro k C A hu hs
    obtain ⟨hC, _, _⟩ : C.val < len ∧ ¬ Taut (cl C.val) ∧ h C.val + k.val + 1 ≤ D0 := by
      simpa [us] using hu
    have hv := π.valid C.val hC
    rw [← cl_of _ hC] at hv
    simp only [st, dif_pos hC] at hs
    cases hj : (π.lines[C.val]'hC).2 with
    | ax A' =>
      rw [hj] at hs hv
      simp only [RStep.ax.injEq] at hs
      subst hs
      exact (show cl C.val = φ A' from hv) ▸ Finset.Subset.refl _
    | lem i => rw [hj] at hs; simp at hs
    | weak j => rw [hj] at hs; simp at hs
    | res i j k' =>
      rw [hj] at hs
      simp only at hs
      split_ifs at hs
  · intro k C i l r hu hs
    obtain ⟨hC, hnt, hdep⟩ : C.val < len ∧ ¬ Taut (cl C.val) ∧ h C.val + k.val + 1 ≤ D0 := by
      simpa [us] using hu
    have hv := π.valid C.val hC
    have hp := hh C.val hC
    rw [← cl_of _ hC] at hv
    simp only [st, dif_pos hC] at hs
    -- a premise `j` of line `C` sits in the next layer
    have next : ∀ j, j < C.val → h j + 1 ≤ h C.val → ¬ Taut (cl j) →
        ∃ hk : k.val + 1 < D0, us ⟨k.val + 1, hk⟩ (sl j C) = true ∧ cl (sl j C).val = cl j := by
      intro j hj hh' hnj
      have hk : k.val + 1 < D0 := by omega
      have hjL : j < L := by omega
      refine ⟨hk, ?_, ?_⟩
      · simp only [us, sl, dif_pos hjL, decide_eq_true_eq]
        exact ⟨by omega, hnj, by omega⟩
      · simp only [sl, dif_pos hjL]
    have single : ∀ j, j < C.val → h j + 1 ≤ h C.val → cl j ⊆ cl C.val →
        RStep.res i1 (sl j C) (sl j C) = (RStep.res i l r : RStep n m L) →
        ∃ hk : k.val + 1 < D0, us ⟨k.val + 1, hk⟩ l = true ∧ us ⟨k.val + 1, hk⟩ r = true ∧
          (cl l.val).erase (i, true) ∪ (cl r.val).erase (i, false) ⊆ cl C.val := by
      intro j hj hh' hsub e
      obtain ⟨hk, u, c⟩ := next j hj hh' (not_taut_sub hsub hnt)
      simp only [RStep.res.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      refine ⟨hk, u, u, ?_⟩
      rw [c]
      exact (Finset.union_subset (Finset.erase_subset _ _) (Finset.erase_subset _ _)).trans hsub
    cases hj : (π.lines[C.val]'hC).2 with
    | ax A' => rw [hj] at hs; simp at hs
    | lem v =>
      rw [hj] at hv
      refine absurd ?_ hnt
      refine ⟨v, ?_, ?_⟩ <;> rw [show cl C.val = {(v, true), (v, false)} from hv] <;> simp
    | weak j =>
      rw [hj] at hs hv hp
      obtain ⟨hjt, E, hE, hsub⟩ := hv
      refine single j hjt (hp j (by simp [ResJust.premises])) ?_ hs
      rw [of_map j E hE]; exact hsub
    | res v j k' =>
      rw [hj] at hs hv hp
      obtain ⟨hjt, hkt, Dj, Dk, hDj, hDk, hij, hik, he⟩ := hv
      have h1 := hp j (by simp [ResJust.premises])
      have h2 := hp k' (by simp [ResJust.premises])
      have e1 := of_map j Dj hDj
      have e2 := of_map k' Dk hDk
      rw [← e1] at hij he
      rw [← e2] at hik he
      simp only at hs
      split_ifs at hs with t1 t2
      · obtain ⟨w, a, b⟩ := t1
        have hwv : w = v := by
          by_contra hwv
          refine hnt ⟨w, ?_, ?_⟩ <;> rw [he] <;> refine Finset.mem_union_left _ ?_ <;>
            refine Finset.mem_erase.2 ⟨by simp [hwv], ?_⟩
          · exact a
          · exact b
        subst hwv
        have hf : (w, false) ∈ cl C.val := by
          rw [he]; exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨by simp, b⟩)
        refine single k' hkt h2 ?_ hs
        intro x hx
        by_cases hx' : x = (w, false)
        · rw [hx']; exact hf
        · rw [he]; exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hx', hx⟩)
      · obtain ⟨w, a, b⟩ := t2
        have hwv : w = v := by
          by_contra hwv
          refine hnt ⟨w, ?_, ?_⟩ <;> rw [he] <;> refine Finset.mem_union_right _ ?_ <;>
            refine Finset.mem_erase.2 ⟨by simp [hwv], ?_⟩
          · exact a
          · exact b
        subst hwv
        have hf : (w, true) ∈ cl C.val := by
          rw [he]; exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨by simp, a⟩)
        refine single j hjt h1 ?_ hs
        intro x hx
        by_cases hx' : x = (w, true)
        · rw [hx']; exact hf
        · rw [he]; exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hx', hx⟩)
      · obtain ⟨hk, u1, c1⟩ := next j hjt h1 t1
        obtain ⟨_, u2, c2⟩ := next k' hkt h2 t2
        simp only [RStep.res.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        refine ⟨hk, u1, u2, ?_⟩
        rw [c1, c2, ← he]
  · refine ⟨?_, ?_, ?_⟩
    · simp only [us, decide_eq_true_eq]
      exact ⟨hj0, tj, by omega⟩
    · simp only [us, decide_eq_true_eq]
      exact ⟨hk0, tk, by omega⟩
    · exact hroot

end RefWPHP.Dev.Layer
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.T44
open RefWPHP RefWPHP.Supplement Filter Topology RefWPHP.Dev.Core RefWPHP.Dev.Layer

theorem growth (ε : ℝ) (hε : 0 < ε) (K W₀ : ℕ) (hK : 4 ≤ ε * K) : ∀ᶠ n : ℕ in atTop,
    W₀ ≤ ⌊(2 : ℝ) ^ (ε * n)⌋₊ / n ∧ 1 ≤ n ∧ 4 ≤ ⌊(2 : ℝ) ^ (ε * n)⌋₊ / n ∧
    n ≤ ⌊(2 : ℝ) ^ (ε * n)⌋₊ / n ∧
    ⌊(2 : ℝ) ^ (ε * n)⌋₊ ≤ (⌊(2 : ℝ) ^ (ε * n)⌋₊ / n) ^ 2 ∧
    2 ^ (2 * n) ≤ (⌊(2 : ℝ) ^ (ε * n)⌋₊ / n) ^ K := by
  set r : ℝ := (2 : ℝ) ^ (ε / 2) with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr1
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 1 / r ^ n < 1 / 4 :=
    ht.eventually_lt_const (by norm_num)
  filter_upwards [hev, eventually_ge_atTop (max (max W₀ 4) 1)] with n hn hnW
  have hnW0 : W₀ ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hnpos : 0 < n := by omega
  set s := ⌊(2 : ℝ) ^ (ε * n)⌋₊ with hs
  set x : ℝ := r ^ n with hx
  have hxpos : 0 < x := pow_pos (by linarith) _
  have h4n : 4 * (n : ℝ) ≤ x := by
    rw [pow_one, div_lt_iff₀ hxpos] at hn
    linarith
  have hx2 : (2 : ℝ) ^ (ε * n) = x ^ 2 := by
    rw [hx, hr, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    push_cast; ring
  have hsle : (s : ℝ) ≤ x ^ 2 := by
    rw [← hx2]; exact Nat.floor_le (by positivity)
  have hslt : x ^ 2 < (s : ℝ) + 1 := by rw [← hx2]; exact Nat.lt_floor_add_one _
  have hmod : (s : ℝ) < ((s / n : ℕ) : ℝ) * n + n := by
    have h1 := Nat.div_add_mod s n
    have h2 := Nat.mod_lt s hnpos
    have : s < s / n * n + n := by rw [Nat.mul_comm]; omega
    exact_mod_cast this
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hWx : x ≤ ((s / n : ℕ) : ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 : ((s / n : ℕ) : ℝ) * n + n ≤ x * n + n := by
      have := mul_le_mul_of_nonneg_right hcon.le (Nat.cast_nonneg (α := ℝ) n)
      linarith
    have h2 : x ^ 2 < x * n + n + 1 := by linarith
    have h3 : 4 * (n : ℝ) * x ≤ x ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right h4n hxpos.le
    have h4 : (n : ℝ) + 1 ≤ 3 * n * x := by
      have : (1 : ℝ) ≤ x := by linarith
      have : (n : ℝ) * 1 ≤ n * x := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      linarith
    nlinarith
  have hnW' : n ≤ s / n := by
    have : (n : ℝ) ≤ ((s / n : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨le_trans hnW0 hnW', by omega, le_trans hn4 hnW', hnW', ?_, ?_⟩
  · have : (s : ℝ) ≤ ((s / n : ℕ) : ℝ) ^ 2 :=
      hsle.trans (pow_le_pow_left₀ hxpos.le hWx 2)
    exact_mod_cast this
  · have h1 : (2 : ℝ) ^ (2 * n) ≤ x ^ K := by
      have e : x ^ K = (2 : ℝ) ^ (ε / 2 * n * K) := by
        rw [hx, hr, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        push_cast; ring
      rw [e, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) n)
      nlinarith
    have : (2 : ℝ) ^ (2 * n) ≤ ((s / n : ℕ) : ℝ) ^ K := h1.trans (pow_le_pow_left₀ hxpos.le hWx K)
    exact_mod_cast this

/-- Theorem 4.4 without the restriction `ε ≤ 1`. -/
theorem hard_exp (hWPHP : WPHPHypothesis) (d : ℕ) (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)), n₀ ≤ n → m ≤ 3 ^ n → Unsat φ →
      ∀ ρ : List (Cedent (RefVar n m ⌊(2 : ℝ) ^ (ε * n)⌋₊)),
        IsPKRefutation d (refCNF φ ⌊(2 : ℝ) ^ (ε * n)⌋₊) ρ →
          ⌊(2 : ℝ) ^ (ε * n)⌋₊ ^ k < derivSize ρ := by
  set K := ⌈4 / ε⌉₊ + 2 * k + 2 with hKdef
  have hK : 4 ≤ ε * K := by
    have h1 : 4 / ε ≤ (K : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (by omega : ⌈4 / ε⌉₊ ≤ K)
    rw [div_le_iff₀ hε] at h1
    linarith
  obtain ⟨W₀, hcore⟩ := core hWPHP d K
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (growth ε hε K W₀ hK)
  refine ⟨n₀, ?_⟩
  intro n m φ hn hm hU
  obtain ⟨hW0, hn1, hW4, hnW, hsW, h2n⟩ := h n hn
  generalize ⌊(2 : ℝ) ^ (ε * n)⌋₊ = s at hW0 hW4 hnW hsW h2n ⊢
  intro ρ hρ
  set W := s / n with hW
  have hK2 : K ≤ 2 ^ K + 1 := by have := Nat.lt_two_pow_self (n := K); omega
  have hWK : W ^ K ≤ W ^ (2 ^ K + 1) := Nat.pow_le_pow_right (by omega) hK2
  have h2nL : 2 ^ n ≤ W ^ (2 ^ K + 1) :=
    (Nat.pow_le_pow_right (by omega) (by omega : n ≤ 2 * n)).trans (h2n.trans hWK)
  have hns : n ≤ s := hnW.trans (Nat.div_le_self _ _)
  have hW2K : W ^ 2 ≤ W ^ K := Nat.pow_le_pow_right (by omega) (by omega)
  have hsK : s ≤ W ^ K := hsW.trans hW2K
  have hsL : s < W ^ (2 ^ K + 1) := by
    have : 2 ≤ 2 ^ K := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_le_of_lt hsW (Nat.pow_lt_pow_right (by omega) (by omega))
  have hmK : m ≤ W ^ K := by
    refine hm.trans (le_trans ?_ h2n)
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  obtain ⟨π⟩ := tree φ hU hn1 (W ^ (2 ^ K + 1)) h2nL
  have := hcore W hW0 n m φ n s π rfl hns hsL (hns.trans hsK) hmK hsK ρ hρ
  refine lt_of_le_of_lt ?_ this
  calc s ^ k ≤ (W ^ 2) ^ k := Nat.pow_le_pow_left hsW _
    _ = W ^ (2 * k) := (pow_mul _ _ _).symm
    _ ≤ W ^ K := Nat.pow_le_pow_right (by omega) (by omega)

theorem poly_le_three (a : ℕ) : ∀ᶠ n : ℕ in atTop, (n + 2) ^ a ≤ 3 ^ n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt a (by norm_num : (1 : ℝ) < 3)
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a / 3 ^ n < 1 / 2 ^ a :=
    ht.eventually_lt_const (by positivity)
  filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2
  have h1 : (n + 2) ^ a ≤ 2 ^ a * n ^ a := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hn
  have h2 : (2 : ℝ) ^ a * (n : ℝ) ^ a ≤ 3 ^ n := by
    rw [one_mul] at hn
    linarith
  have h3 : 2 ^ a * n ^ a ≤ 3 ^ n := by exact_mod_cast h2
  exact h1.trans h3

theorem natural (hWPHP : WPHPHypothesis) (d : ℕ) (N M : ℕ → ℕ)
    (φ : (n : ℕ) → Fin (M n) → Finset (Lit (N n))) (s : ℕ → ℕ)
    (ht : IsNaturallyTight N M φ s) (k : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ ρ : List (Cedent (RefVar (N n) (M n) (s n))),
        IsPKRefutation d (refCNF (φ n) (s n)) ρ → s n ^ k < derivSize ρ := by
  obtain ⟨hU, ⟨a, ha⟩, ⟨b, hb, n₁, hbs⟩, c, η, hη, n₂, htight⟩ := ht
  set η' : ℝ := min η 1 with hη'
  have hη'0 : 0 < η' := lt_min hη one_pos
  set q := ⌈2 / η'⌉₊ with hq
  set p := ⌈(q : ℝ) / b⌉₊ with hp
  set K := q * c + q * k + (p + 1) * a + q + 2 with hKdef
  obtain ⟨W₀, hcore⟩ := core hWPHP d K
  -- `s n` tends to infinity
  have hsinf : Tendsto (fun n => (s n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop n₁] with n hn
    exact hbs n hn
  set T : ℝ := (2 * (max W₀ 4 + 1 : ℕ) : ℝ) with hT
  have hev : ∀ᶠ n in atTop, T ≤ (s n : ℝ) ^ η' ∧ (2 : ℝ) ≤ (s n : ℝ) := by
    refine Filter.Eventually.and ?_ (hsinf.eventually_ge_atTop 2)
    exact ((tendsto_rpow_atTop hη'0).comp hsinf).eventually_ge_atTop T
  obtain ⟨n₃, h3⟩ := eventually_atTop.1 hev
  refine ⟨max (max n₁ n₂) n₃, ?_⟩
  intro n hn ρ hρ
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n₃ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hTs, hs2R⟩ := h3 n hn3
  have hs2 : 2 ≤ s n := by exact_mod_cast hs2R
  obtain ⟨hlow, π, hlen, D0, hdep, hD0⟩ := htight n hn2
  have hne : ∀ A, φ n A ≠ ∅ := by
    intro A hA
    let π0 : ResRefutation (φ n) :=
      { lines := [(∅, ResJust.ax A)]
        valid := by
          intro t ht
          have : t = 0 := by simp at ht; omega
          subst this
          simp [ResLineOK, hA]
        last := by simp }
    have := hlow π0
    simp [ResRefutation.length, π0] at this
    omega
  have hN1 : 1 ≤ N n := by
    by_contra h0
    have h0' : N n = 0 := by omega
    obtain ⟨A, _⟩ := hU n (fun _ => false)
    apply hne A
    refine Finset.eq_empty_of_forall_notMem fun x _ => ?_
    have := x.1.isLt
    omega
  set W := s n / D0 with hWdef
  have hsR1 : (1 : ℝ) ≤ (s n : ℝ) := by linarith
  have hD0' : (D0 : ℝ) ≤ (s n : ℝ) ^ (1 - η') := by
    refine hD0.trans (Real.rpow_le_rpow_of_exponent_le hsR1 ?_)
    have := min_le_left η 1
    linarith
  have hmaxpos : 0 < D0 → True := fun _ => trivial
  obtain ⟨hD1, ⟨πL1⟩⟩ := ofRes (φ n) π D0 hdep hN1 hne (max π.length 1) (le_max_left _ _)
  have hD0pos : (0 : ℝ) < D0 := by exact_mod_cast hD1
  have hsplit : (s n : ℝ) ^ η' * (s n : ℝ) ^ (1 - η') = (s n : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    have : η' + (1 - η') = 1 := by ring
    rw [this, Real.rpow_one]
  have hquot : (s n : ℝ) ^ η' ≤ (s n : ℝ) / D0 := by
    rw [le_div_iff₀ hD0pos]
    calc (s n : ℝ) ^ η' * D0 ≤ (s n : ℝ) ^ η' * (s n : ℝ) ^ (1 - η') :=
          mul_le_mul_of_nonneg_left hD0' (by positivity)
      _ = s n := hsplit
  have hfl : (s n : ℝ) / D0 < (W : ℝ) + 1 := by
    have h1 := Nat.div_add_mod (s n) D0
    have h2 := Nat.mod_lt (s n) hD1
    have : s n < (W + 1) * D0 := by rw [Nat.add_mul, one_mul, Nat.mul_comm, hWdef]; omega
    rw [div_lt_iff₀ hD0pos]
    exact_mod_cast this
  have hBR : ((max W₀ 4 : ℕ) : ℝ) ≤ W := by
    have : T = 2 * (((max W₀ 4 : ℕ) : ℝ) + 1) := by rw [hT]; push_cast; ring
    have h0 : (0 : ℝ) ≤ ((max W₀ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hB : max W₀ 4 ≤ W := by exact_mod_cast hBR
  have hW0 : W₀ ≤ W := le_trans (le_max_left _ _) hB
  have hW4 : 4 ≤ W := le_trans (le_max_right _ _) hB
  have hW4R : (4 : ℝ) ≤ W := by exact_mod_cast hW4
  have hsη : (s n : ℝ) ^ η' ≤ (W : ℝ) ^ 2 := by
    have : (s n : ℝ) ^ η' ≤ (W : ℝ) + 1 := by linarith
    nlinarith
  have hsq : s n ≤ W ^ q := by
    have h1 : (s n : ℝ) ≤ (W : ℝ) ^ (2 / η') := by
      have h2 : ((s n : ℝ) ^ η') ^ (1 / η') ≤ ((W : ℝ) ^ 2) ^ (1 / η') :=
        Real.rpow_le_rpow (by positivity) hsη (by positivity)
      rw [← Real.rpow_mul (by positivity), mul_one_div, div_self hη'0.ne', Real.rpow_one,
        ← Real.rpow_natCast (W : ℝ) 2, ← Real.rpow_mul (by positivity), mul_one_div] at h2
      exact_mod_cast h2
    have h3' : (W : ℝ) ^ (2 / η') ≤ (W : ℝ) ^ (q : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h3'
    exact_mod_cast h1.trans h3'
  have hnp : n ≤ W ^ p := by
    have h1 : (n : ℝ) ^ b ≤ (W : ℝ) ^ (q : ℝ) := by
      rw [Real.rpow_natCast]
      refine (hbs n hn1).trans ?_
      exact_mod_cast hsq
    have h2 : ((n : ℝ) ^ b) ^ (1 / b) ≤ ((W : ℝ) ^ (q : ℝ)) ^ (1 / b) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul (by positivity), mul_one_div, div_self hb.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), mul_one_div] at h2
    have h3' : (W : ℝ) ^ ((q : ℝ) / b) ≤ (W : ℝ) ^ (p : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h3'
    exact_mod_cast h2.trans h3'
  have hpow : ∀ e, e ≤ K → W ^ e ≤ W ^ K := fun e h => Nat.pow_le_pow_right (by omega) h
  have hpoly : (n + 2) ^ a ≤ W ^ K := by
    have h1 : n + 2 ≤ W ^ (p + 1) := by
      have h2 : 1 ≤ W ^ p := Nat.one_le_pow _ _ (by omega)
      have h3 : W ^ p * 4 ≤ W ^ p * W := Nat.mul_le_mul_left _ hW4
      rw [pow_succ]; omega
    refine (Nat.pow_le_pow_left h1 a).trans ?_
    rw [← pow_mul]
    exact hpow _ (by omega)
  have hsK : s n ≤ W ^ K := hsq.trans (hpow _ (by omega))
  have hK2 : K ≤ 2 ^ K + 1 := by have := Nat.lt_two_pow_self (n := K); omega
  have hKL : W ^ K ≤ W ^ (2 ^ K + 1) := Nat.pow_le_pow_right (by omega) hK2
  have hlenL : π.length ≤ W ^ (2 ^ K + 1) := by
    refine le_trans hlen (le_trans (Nat.pow_le_pow_left hsq c) (le_trans ?_ hKL))
    rw [← pow_mul]
    exact hpow _ (by omega)
  have hsL : s n < W ^ (2 ^ K + 1) := by
    refine lt_of_le_of_lt hsq (Nat.pow_lt_pow_right (by omega) ?_)
    have : q < K := by omega
    omega
  have hDs : D0 ≤ s n := by
    have h1 : (D0 : ℝ) ≤ s n := by
      refine hD0'.trans ?_
      have := Real.rpow_le_rpow_of_exponent_le hsR1 (show 1 - η' ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    exact_mod_cast h1
  obtain ⟨_, ⟨πL⟩⟩ := ofRes (φ n) π D0 hdep hN1 hne (W ^ (2 ^ K + 1)) hlenL
  have := hcore W hW0 (N n) (M n) (φ n) D0 (s n) πL rfl hDs hsL
    ((ha n).1.trans hpoly) ((ha n).2.trans hpoly) hsK ρ hρ
  refine lt_of_le_of_lt ?_ this
  refine (Nat.pow_le_pow_left hsq k).trans ?_
  rw [← pow_mul]
  exact hpow _ (by omega)

theorem theorem_4_5 (hW : WPHPHypothesis) :
    (∀ (d : ℕ) (N M : ℕ → ℕ) (φ : (n : ℕ) → Fin (M n) → Finset (Lit (N n))) (s : ℕ → ℕ),
      IsNaturallyTight N M φ s → ∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ ρ : List (Cedent (RefVar (N n) (M n) (s n))),
          IsPKRefutation d (refCNF (φ n) (s n)) ρ → s n ^ k < derivSize ρ) ∧
    (∀ (d : ℕ) (M : ℕ → ℕ) (φ : (n : ℕ) → Fin (M n) → Finset (Lit n)) (ε : ℝ),
      IsMaximallyHard M φ ε → ∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ ρ : List (Cedent (RefVar n (M n) ⌊(2 : ℝ) ^ (ε * n)⌋₊)),
          IsPKRefutation d (refCNF (φ n) ⌊(2 : ℝ) ^ (ε * n)⌋₊) ρ →
            ⌊(2 : ℝ) ^ (ε * n)⌋₊ ^ k < derivSize ρ) := by
  refine ⟨fun d N M φ s h k => natural hW d N M φ s h k, ?_⟩
  intro d M φ ε h k
  obtain ⟨hU, ⟨a, ha⟩, hε, _⟩ := h
  obtain ⟨n₀, h0⟩ := hard_exp hW d ε hε k
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (poly_le_three a)
  refine ⟨max n₀ n₁, fun n hn ρ hρ => ?_⟩
  exact h0 (φ n) (le_trans (le_max_left _ _) hn) ((ha n).trans (h1 n (le_trans (le_max_right _ _) hn)))
    (hU n) ρ hρ

end RefWPHP.Dev.T44
end

section
namespace RefWPHP

namespace Supplement

theorem chk_theorem_4_5 (hW : WPHPHypothesis) :
    (∀ (d : ℕ) (N M : ℕ → ℕ) (φ : (n : ℕ) → Fin (M n) → Finset (Lit (N n))) (s : ℕ → ℕ),
      IsNaturallyTight N M φ s → ∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ ρ : List (Cedent (RefVar (N n) (M n) (s n))),
          IsPKRefutation d (refCNF (φ n) (s n)) ρ → s n ^ k < derivSize ρ) ∧
    (∀ (d : ℕ) (M : ℕ → ℕ) (φ : (n : ℕ) → Fin (M n) → Finset (Lit n)) (ε : ℝ),
      IsMaximallyHard M φ ε → ∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ ρ : List (Cedent (RefVar n (M n) ⌊(2 : ℝ) ^ (ε * n)⌋₊)),
          IsPKRefutation d (refCNF (φ n) ⌊(2 : ℝ) ^ (ε * n)⌋₊) ρ →
            ⌊(2 : ℝ) ^ (ε * n)⌋₊ ^ k < derivSize ρ) := RefWPHP.Dev.T44.theorem_4_5 hW

end Supplement

end RefWPHP
end

theorem solution : type_of% @RefWPHP.Supplement.chk_theorem_4_5 := @RefWPHP.Supplement.chk_theorem_4_5
