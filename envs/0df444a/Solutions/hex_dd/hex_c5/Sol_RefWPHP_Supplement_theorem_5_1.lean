-- Prove2me | solution 1 for RefWPHP.Supplement.theorem_5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:13:26.578611+00:00
-- url     : https://prove2.me/submissions/dea796b9-d97e-4adf-9153-fbc2f73c1154
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_5a.hex_9f.Def_RefWPHP_LayeredRef
import Definitions.hex_5c.hex_29.Def_RefWPHP_sigma
import Definitions.hex_4d.hex_0d.Def_RefWPHP_refCNF
import Definitions.hex_73.hex_da.Def_RefWPHP_Supplement_Unsat
import Definitions.hex_b4.hex_8f.Def_RefWPHP_Supplement_WPHPHypothesis
import Definitions.hex_8d.hex_c7.Def_RefWPHP_Supplement_PKAutomatable
import Definitions.hex_b7.hex_8f.Def_RefWPHP_Supplement_CNFSATSubexp
import Theorems.hex_82.hex_1a.Thm_RefWPHP_Supplement_theorem_4_4
import Theorems.hex_84.hex_08.Thm_RefWPHP_Supplement_theorem_5_1_algorithm

section
set_option autoImplicit false

namespace RefWPHP.Dev.Basic

open PKFormula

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

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

end RefWPHP.Dev.Basic
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.P51
open RefWPHP RefWPHP.Supplement PKFormula RefWPHP.Dev.Basic

section
variable {V : Type} {Φ : Set (Cedent V)} {d M : ℕ}

def Lt (Γ : Cedent V) : Prop := (∀ x ∈ Γ, depth x = 0) ∧ Γ.length ≤ M

def Ok (d : ℕ) (Φ : Set (Cedent V)) (ρ : List (Cedent V)) : Prop := IsPKDerivation d Φ ρ

/-- at most `n` further lines of length `≤ M` lead from `ρ` to a derivation `P` holds of. -/
def Ext (d M : ℕ) (Φ : Set (Cedent V)) (ρ : List (Cedent V)) (P : List (Cedent V) → Prop)
    (n : ℕ) : Prop :=
  ∃ E, Ok d Φ (ρ ++ E) ∧ P (ρ ++ E) ∧ E.length ≤ n ∧ ∀ Δ ∈ E, Lt (M := M) Δ

theorem ext_refl {ρ : List (Cedent V)} {P : List (Cedent V) → Prop} (h : Ok d Φ ρ) (hp : P ρ)
    (n : ℕ) : Ext d M Φ ρ P n := ⟨[], by simpa using h, by simpa using hp, by simp, by simp⟩

theorem ext_bind {ρ : List (Cedent V)} {P Q : List (Cedent V) → Prop} {n m k : ℕ}
    (h : Ext d M Φ ρ P n) (f : ∀ ρ', Ok d Φ ρ' → ρ ⊆ ρ' → P ρ' → Ext d M Φ ρ' Q m)
    (hk : n + m ≤ k) : Ext d M Φ ρ Q k := by
  obtain ⟨E, h1, h2, h3, h4⟩ := h
  obtain ⟨F, g1, g2, g3, g4⟩ := f _ h1 (List.subset_append_left _ _) h2
  refine ⟨E ++ F, by simpa [List.append_assoc] using g1, by simpa [List.append_assoc] using g2,
    by simp; omega, fun Δ hΔ => ?_⟩
  rcases List.mem_append.1 hΔ with h | h
  · exact h4 _ h
  · exact g4 _ h

theorem ext_step {ρ : List (Cedent V)} {Γ : Cedent V} (h : Ok d Φ ρ) (hs : PKStep Φ ρ Γ)
    (hΓ : Lt (M := M) Γ) : Ext d M Φ ρ (fun σ => Γ ∈ σ) 1 :=
  ⟨[Γ], isPK_snoc h hs (fun x hx => by rw [hΓ.1 x hx]; exact Nat.zero_le _), by simp, by simp,
    by simpa using hΓ⟩

def Av (Φ : Set (Cedent V)) (ρ : List (Cedent V)) (Γ : Cedent V) : Prop := Γ ∈ ρ ∨ Γ ∈ Φ

theorem av_mono {ρ ρ' : List (Cedent V)} {Γ : Cedent V} (h : Av Φ ρ Γ) (s : ρ ⊆ ρ') :
    Av Φ ρ' Γ := h.imp (fun x => s x) id

theorem ext_weak {ρ : List (Cedent V)} {Γ Δ : Cedent V} (h : Ok d Φ ρ) (ha : Av Φ ρ Γ)
    (hΓ : Lt (M := M) Γ) (hs : Γ ⊆ Δ) (hΔ : Lt (M := M) Δ) :
    Ext d M Φ ρ (fun σ => Δ ∈ σ) 2 := by
  rcases ha with ha | ha
  · obtain ⟨E, a, b, c, e⟩ := ext_step h (PKStep.weak Γ Δ ha hs) hΔ
    exact ⟨E, a, b, by omega, e⟩
  · exact ext_bind (ext_step h (PKStep.hyp Γ ha) hΓ)
      (fun ρ' h' _ m => ext_step h' (PKStep.weak Γ Δ m hs) hΔ) le_rfl

/-- cut on a variable, from two available cedents. -/
theorem ext_cut {ρ : List (Cedent V)} {v : V} {G A B : Cedent V} (h : Ok d Φ ρ)
    (ha : Av Φ ρ A) (hb : Av Φ ρ B) (lA : Lt (M := M) A) (lB : Lt (M := M) B)
    (sA : A ⊆ pos v :: G) (sB : B ⊆ neg v :: G) (hG : ∀ x ∈ G, depth x = 0)
    (hl : G.length + 1 ≤ M) : Ext d M Φ ρ (fun σ => G ∈ σ) 5 := by
  have l1 : Lt (M := M) (pos v :: G) := ⟨by simpa [depth] using hG, by simpa using hl⟩
  have l2 : Lt (M := M) (neg v :: G) := ⟨by simpa [depth] using hG, by simpa using hl⟩
  refine ext_bind (ext_weak h ha lA sA l1) (fun ρ1 h1 s1 m1 => ?_) (show 2 + 3 ≤ 5 by omega)
  refine ext_bind (ext_weak h1 (av_mono hb s1) lB sB l2) (fun ρ2 h2 s2 m2 => ?_)
    (show 2 + 1 ≤ 3 by omega)
  exact ext_step h2 (PKStep.cut1 (pos v) G (s2 m1) (by simpa [dual] using m2))
    ⟨hG, by omega⟩

/-- eliminate a list of positive literals, each refuted by an available cedent. -/
theorem ext_elim {C : Cedent V} (hC : ∀ x ∈ C, depth x = 0) :
    ∀ (L : List V), L.length + C.length + 1 ≤ M →
      ∀ ρ : List (Cedent V), Ok d Φ ρ → Av Φ ρ (L.map pos ++ C) →
        (∀ x ∈ L.map (pos : V → PKFormula V) ++ C, depth x = 0) →
        (∀ v ∈ L, ∃ A, A ⊆ neg v :: C ∧ Lt (M := M) A ∧ Av Φ ρ A) →
        Ext d M Φ ρ (fun σ => Av Φ σ C) (5 * L.length) := by
  intro L
  induction L with
  | nil => intro _ ρ h ha _ _; exact ext_refl h (by simpa using ha) _
  | cons v L ih =>
    intro hl ρ h ha hd hn
    simp only [List.length_cons] at hl
    have dL : ∀ x ∈ L.map (pos : V → PKFormula V) ++ C, depth x = 0 := fun x hx =>
      hd x (by
        rcases List.mem_append.1 hx with h | h
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
        · exact List.mem_append_right _ h)
    obtain ⟨G, gs, gl, ga⟩ := hn v (by simp)
    have lA : Lt (M := M) ((v :: L).map pos ++ C) := ⟨hd, by simp; omega⟩
    refine ext_bind (ext_cut (v := v) (G := L.map pos ++ C) h ha ga lA gl
      (by simp) (List.Subset.trans gs (List.cons_subset_cons _ (List.subset_append_right _ _)))
      dL (by simp; omega)) (fun ρ1 h1 s1 m1 => ?_)
      (show 5 + 5 * L.length ≤ 5 * (v :: L).length by simp; omega)
    exact ih (by omega) ρ1 h1 (Or.inl m1) dL (fun w hw => by
      obtain ⟨G, a, b, c⟩ := hn w (by simp [hw])
      exact ⟨G, a, b, av_mono c s1⟩)

end

section
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {s : ℕ} (a : Fin n → Bool) {d : ℕ}

open RefVar

def tv (B : Fin (s + 1)) : List (RefVar n m s) := (List.finRange n).map fun i => lit B (i, a i)

def tl (B : Fin (s + 1)) : Cedent (RefVar n m s) := (tv (m := m) a B).map pos

def T (B : Fin (s + 1)) : Cedent (RefVar n m s) := neg (enable B) :: tl a B

theorem tl_len (B : Fin (s + 1)) : (tl (m := m) a B).length = n := by simp [tl, tv]

theorem tl_d (B : Fin (s + 1)) : ∀ x ∈ tl (m := m) a B, depth x = 0 := by
  intro x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx
  simp [depth]

def ptr (side : Bool) (B B' : Fin (s + 1)) : RefVar n m s :=
  if side then lpoint B B' else rpoint B B'

variable (φ) in
abbrev Ax : Set (Cedent (RefVar n m s)) := refCNF φ s

theorem ax12 {side : Bool} {B B' : Fin (s + 1)} {i : Fin n} {ℓ : Lit n} (h : B' < B)
    (hℓ : ℓ ≠ (i, side)) :
    [neg (enable B), neg (res B i), neg (ptr side B B'), neg (lit B' ℓ), pos (lit B ℓ)] ∈
      Ax φ (s := s) := by
  cases side
  · exact Or.inr (Or.inl ⟨B, B', i, ℓ, h, hℓ, rfl⟩)
  · exact Or.inl ⟨B, B', i, ℓ, h, hℓ, rfl⟩

theorem ax3 {B : Fin (s + 1)} {A : Fin m} {ℓ : Lit n} (h : ℓ ∈ φ A) :
    [neg (enable B), neg (weak B A), pos (lit B ℓ)] ∈ Ax φ (s := s) :=
  Or.inr (Or.inr (Or.inl ⟨B, A, ℓ, h, rfl⟩))

theorem ax4 (B : Fin (s + 1)) :
    neg (enable B) :: neg (derived B) :: ((List.finRange n).map fun i => pos (res B i)) ∈
      Ax φ (s := s) := Or.inr (Or.inr (Or.inr (Or.inl ⟨B, rfl⟩)))

theorem ax5 (B : Fin (s + 1)) :
    neg (enable B) :: pos (derived B) :: ((List.finRange m).map fun A => pos (weak B A)) ∈
      Ax φ (s := s) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨B, rfl⟩))))

theorem ax67 (side : Bool) (B : Fin (s + 1)) :
    neg (enable B) :: neg (derived B) ::
      (((List.finRange (s + 1)).filter (· < B)).map fun B' => pos (ptr side B B')) ∈
      Ax φ (s := s) := by
  cases side
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨B, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨B, rfl⟩)))))

theorem ax89 {side : Bool} {B B' : Fin (s + 1)} (h : B' < B) :
    [neg (enable B), neg (ptr side B B'), pos (enable B')] ∈ Ax φ (s := s) := by
  cases side
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨B, B', h, rfl⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨B, B', h, rfl⟩)))))))

theorem ax10 (ℓ : Lit n) : [neg (lit (Fin.last s) ℓ)] ∈ Ax φ (s := s) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨ℓ, rfl⟩)))))))))

theorem ax11 : [pos (enable (Fin.last s))] ∈ Ax φ (s := s) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))

theorem lt_lits {M : ℕ} (Γ : Cedent (RefVar n m s)) (h1 : ∀ x ∈ Γ, depth x = 0)
    (h2 : Γ.length ≤ M) : Lt (M := M) Γ := ⟨h1, h2⟩

def Mx (n m s : ℕ) : ℕ := 2 * (n + m + s + 2) + 10

def Cost (n m s : ℕ) : ℕ :=
  (n * ((s + 1) * (5 + 5 * n + 2) + 5 * (s + 1) + 4 + 2) + 5 * n + 2) + (5 * m + 2) + 5 + 4

/-- derive `T B` from the `T B'` for `B' < B`. -/
theorem block (ha : ∀ A, ∃ ℓ ∈ φ A, a ℓ.1 = ℓ.2) (B : Fin (s + 1))
    (ρ : List (Cedent (RefVar n m s))) (h : Ok d (Ax φ) ρ)
    (prev : ∀ B' < B, T a B' ∈ ρ) :
    Ext d (Mx n m s) (Ax φ) ρ (fun σ => T a B ∈ σ) (Cost n m s) := by
  have hM : Mx n m s = 2 * (n + m + s + 2) + 10 := rfl
  set M := Mx n m s with hMdef
  set Tl := tl (m := m) a B with hTl
  have lT : Tl.length = n := tl_len a B
  have dT : ∀ x ∈ Tl, depth x = 0 := tl_d a B
  set E : Cedent (RefVar n m s) := neg (enable B) :: neg (derived B) :: Tl with hE
  have dE : ∀ x ∈ E, depth x = 0 := by
    intro x hx
    simp only [hE, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · simp [depth]
    · simp [depth]
    · exact dT x hx
  have lE : E.length = n + 2 := by simp [hE, lT]
  -- the clause for one pivot
  have piv : ∀ (i : Fin n) (σ : List (Cedent (RefVar n m s))), Ok d (Ax φ) σ → ρ ⊆ σ →
      Ext d M (Ax φ) σ (fun τ => (neg (res B i) :: E) ∈ τ)
        ((s + 1) * (5 + 5 * n + 2) + 5 * (s + 1) + 4) := by
    intro i σ hσ hsub
    set side := !a i with hside
    set D : Cedent (RefVar n m s) := neg (res B i) :: E with hD
    have dD : ∀ x ∈ D, depth x = 0 := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [depth]
      · exact dE x hx
    have lD : D.length = n + 3 := by simp [hD, lE]
    let C : Fin (s + 1) → Cedent (RefVar n m s) := fun B' =>
      neg (ptr side B B') :: neg (enable B) :: neg (res B i) :: Tl
    have dC : ∀ B', ∀ x ∈ C B', depth x = 0 := by
      intro B' x hx
      simp only [C, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · simp [depth]
      · simp [depth]
      · simp [depth]
      · exact dT x hx
    have lC : ∀ B', (C B').length = n + 3 := fun B' => by simp [C, lT]
    have one : ∀ B' < B, ∀ τ, Ok d (Ax φ) τ → ρ ⊆ τ →
        Ext d M (Ax φ) τ (fun υ => C B' ∈ υ) (5 + 5 * n + 2) := by
      intro B' hB' τ hτ hs
      set G : Cedent (RefVar n m s) := (tv (m := m) a B').map pos ++ C B' with hG
      have dG : ∀ x ∈ G, depth x = 0 := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact tl_d a B' x hx
        · exact dC B' x hx
      have ltv : (tv (m := m) a B').length = n := by simp [tv]
      have lG : G.length = 2 * n + 3 := by simp [hG, ltv, lC]; omega
      have c1 : Ext d M (Ax φ) τ (fun υ => G ∈ υ) 5 := by
        refine ext_cut (v := enable B') (G := G) hτ
          (A := [neg (enable B), neg (ptr side B B'), pos (enable B')]) (B := T a B')
          (Or.inr (ax89 hB')) (Or.inl (hs (prev B' hB')))
          (lt_lits _ (by simp [depth]) (by simp; omega))
          (lt_lits _ (by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · simp [depth]
            · exact tl_d a B' x hx) (by simp [T, tl_len]; omega))
          ?_ ?_ dG (by omega)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [C]))
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [C]))
          · exact List.mem_cons_self
        · exact List.cons_subset_cons _ (List.subset_append_left _ _)
      refine ext_bind c1 (fun τ1 h1 _ m1 => ?_) (show 5 + (5 * n + 2) ≤ 5 + 5 * n + 2 by omega)
      have e2 := ext_elim (Φ := Ax φ) (d := d) (M := M) (C := C B') (dC B')
        (tv (m := m) a B') (by rw [ltv, lC]; omega) τ1 h1 (Or.inl m1) dG (by
          intro v hv
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 hv
          have hne : (j, a j) ≠ ((i, side) : Lit n) := by
            intro e
            obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
            rw [e1, hside] at e2
            cases h' : a i <;> rw [h'] at e2 <;> exact Bool.noConfusion e2
          refine ⟨[neg (enable B), neg (res B i), neg (ptr side B B'), neg (lit B' (j, a j)),
            pos (lit B (j, a j))], ?_, lt_lits _ (by simp [depth]) (by simp; omega),
            Or.inr (ax12 hB' hne)⟩
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · simp [C]
          · simp [C]
          · simp [C]
          · exact List.mem_cons_self
          · simp only [C, List.mem_cons]
            exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.2 ⟨_,
              List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩, rfl⟩)))))
      rw [ltv] at e2
      refine ext_bind e2 (fun τ2 h2 _ m2 => ?_) le_rfl
      exact ext_weak h2 m2 (lt_lits _ (dC B') (by rw [lC]; omega)) (List.Subset.refl _)
        (lt_lits _ (dC B') (by rw [lC]; omega))
    -- all pointers
    set Ls := (List.finRange (s + 1)).filter (· < B) with hLs
    have lLs : Ls.length ≤ s + 1 := (List.length_filter_le _ _).trans (by simp)
    have many : ∀ (l : List (Fin (s + 1))), (∀ B' ∈ l, B' < B) → ∀ τ, Ok d (Ax φ) τ → ρ ⊆ τ →
        Ext d M (Ax φ) τ (fun υ => ∀ B' ∈ l, C B' ∈ υ) (l.length * (5 + 5 * n + 2)) := by
      intro l
      induction l with
      | nil => intro _ τ hτ _; exact ext_refl hτ (by simp) _
      | cons x l ih =>
        intro hl τ hτ hs
        refine ext_bind (one x (hl x (by simp)) τ hτ hs) (fun τ1 h1 s1 m1 => ?_)
          (show (5 + 5 * n + 2) + l.length * (5 + 5 * n + 2) ≤ _ by
            simp only [List.length_cons]; rw [Nat.add_mul]; omega)
        obtain ⟨F, f1, f2, f3, f4⟩ := ih (fun y hy => hl y (by simp [hy])) τ1 h1
          (List.Subset.trans hs s1)
        refine ⟨F, f1, fun y hy => ?_, f3, f4⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_append_left _ m1
        · exact f2 y hy
    have hmul : Ls.length * (5 + 5 * n + 2) ≤ (s + 1) * (5 + 5 * n + 2) :=
      Nat.mul_le_mul_right _ lLs
    refine ext_bind (many Ls (fun B' hB' => by simpa [hLs] using (List.mem_filter.1 hB').2) σ hσ
      hsub) (fun σ1 h1 _ m1 => ?_)
      (show Ls.length * (5 + 5 * n + 2) + (5 * (s + 1) + 4) ≤ _ by omega)
    have dP : ∀ x ∈ (Ls.map (ptr side B)).map pos ++ D, depth x = 0 := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx; simp [depth]
      · exact dD x hx
    have lP : ((Ls.map (ptr side B)).map pos ++ D).length ≤ M := by
      simp only [List.length_append, List.length_map, lD]; omega
    have e0 := ext_weak (Φ := Ax φ) (d := d) (M := M)
      (Δ := (Ls.map (ptr side B)).map pos ++ D) h1 (Or.inr (ax67 side B))
      (lt_lits _ (by
        intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | rfl | ⟨_, _, rfl⟩ <;> simp [depth]) (by
        simp only [List.length_cons, List.length_map, ← hLs]; omega))
      (by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact List.mem_append_right _ (by simp [hD, hE])
        · exact List.mem_append_right _ (by simp [hD, hE])
        · refine List.mem_append_left _ ?_
          rw [List.map_map]
          exact hx) (lt_lits _ dP lP)
    refine ext_bind e0 (fun σ2 h2 s2 m2 => ?_)
      (show 2 + (5 * (s + 1) + 2) ≤ 5 * (s + 1) + 4 by omega)
    have e1 := ext_elim (Φ := Ax φ) (d := d) (M := M) (C := D) dD (Ls.map (ptr side B))
      (by rw [List.length_map, lD]; omega) σ2 h2 (Or.inl m2) dP (by
        intro v hv
        obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hv
        refine ⟨C B', ?_, lt_lits _ (dC B') (by rw [lC]; omega), Or.inl (s2 (m1 B' hB'))⟩
        intro x hx
        simp only [C, hD, hE, List.mem_cons] at hx ⊢
        tauto)
    rw [List.length_map] at e1
    refine ext_bind e1 (fun σ3 h3 _ m3 => ?_) (show 5 * Ls.length + 2 ≤ 5 * (s + 1) + 2 by omega)
    exact ext_weak h3 m3 (lt_lits _ dD (by omega)) (List.Subset.refl _) (lt_lits _ dD (by omega))
  -- all pivots
  have pivs : ∀ (l : List (Fin n)) (σ : List (Cedent (RefVar n m s))), Ok d (Ax φ) σ → ρ ⊆ σ →
      Ext d M (Ax φ) σ (fun τ => ∀ i ∈ l, (neg (res B i) :: E) ∈ τ)
        (l.length * ((s + 1) * (5 + 5 * n + 2) + 5 * (s + 1) + 4 + 2)) := by
    intro l
    induction l with
    | nil => intro σ hσ _; exact ext_refl hσ (by simp) _
    | cons x l ih =>
      intro σ hσ hs
      refine ext_bind (piv x σ hσ hs) (fun σ1 h1 s1 m1 => ?_)
        (show ((s + 1) * (5 + 5 * n + 2) + 5 * (s + 1) + 4) +
          l.length * ((s + 1) * (5 + 5 * n + 2) + 5 * (s + 1) + 4 + 2) ≤ _ by
          simp only [List.length_cons]
          rw [Nat.add_mul l.length]; omega)
      obtain ⟨F, f1, f2, f3, f4⟩ := ih σ1 h1 (List.Subset.trans hs s1)
      refine ⟨F, f1, fun y hy => ?_, f3, f4⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_append_left _ m1
      · exact f2 y hy
  -- the derived case
  have derivedC : ∀ (σ : List (Cedent (RefVar n m s))), Ok d (Ax φ) σ → ρ ⊆ σ →
      Ext d M (Ax φ) σ (fun τ => E ∈ τ)
        (n * ((s + 1) * (5 + 5 * n + 2) + 5 * (s + 1) + 4 + 2) + 5 * n + 2 + 2) := by
    intro σ hσ hs
    have p := pivs (List.finRange n) σ hσ hs
    rw [List.length_finRange] at p
    refine ext_bind p (fun σ1 h1 _ m1 => ?_)
      (show _ + (2 + (5 * n + 2)) ≤ _ by omega)
    have dP : ∀ x ∈ ((List.finRange n).map (res B)).map pos ++ E, depth x = 0 := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx; simp [depth]
      · exact dE x hx
    have lP : (((List.finRange n).map (res (m := m) (s := s) B)).map pos ++ E).length ≤ M := by
      simp only [List.length_append, List.length_map, List.length_finRange, lE]; omega
    have e0 := ext_weak (Φ := Ax φ) (d := d) (M := M)
      (Δ := ((List.finRange n).map (res B)).map pos ++ E) h1 (Or.inr (ax4 B))
      (lt_lits _ (by
        intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | rfl | ⟨_, _, rfl⟩ <;> simp [depth]) (by
        simp only [List.length_cons, List.length_map, List.length_finRange]; omega))
      (by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact List.mem_append_right _ (by simp [hE])
        · exact List.mem_append_right _ (by simp [hE])
        · refine List.mem_append_left _ ?_
          rw [List.map_map]
          exact hx) (lt_lits _ dP lP)
    refine ext_bind e0 (fun σ2 h2 s2 m2 => ?_) le_rfl
    have e1 := ext_elim (Φ := Ax φ) (d := d) (M := M) (C := E) dE ((List.finRange n).map (res B))
      (by rw [List.length_map, List.length_finRange, lE]; omega) σ2 h2 (Or.inl m2) dP (by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
        refine ⟨neg (res B i) :: E, List.Subset.refl _,
          lt_lits _ ?_ (by simp only [List.length_cons, lE]; omega),
          Or.inl (s2 (m1 i hi))⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp [depth]
        · exact dE x hx)
    rw [List.length_map, List.length_finRange] at e1
    refine ext_bind e1 (fun σ3 h3 _ m3 => ?_) le_rfl
    exact ext_weak h3 m3 (lt_lits _ dE (by omega)) (List.Subset.refl _) (lt_lits _ dE (by omega))
  -- the weakening case
  set F : Cedent (RefVar n m s) := pos (derived B) :: neg (enable B) :: Tl with hF
  have dF : ∀ x ∈ F, depth x = 0 := by
    intro x hx
    simp only [hF, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · simp [depth]
    · simp [depth]
    · exact dT x hx
  have lF : F.length = n + 2 := by simp [hF, lT]
  have weakC : ∀ (σ : List (Cedent (RefVar n m s))), Ok d (Ax φ) σ →
      Ext d M (Ax φ) σ (fun τ => F ∈ τ) (5 * m + 2 + 2) := by
    intro σ hσ
    have dP : ∀ x ∈ ((List.finRange m).map (RefVar.weak (n := n) B)).map pos ++ F,
        depth x = 0 := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx; simp [depth]
      · exact dF x hx
    have lP : (((List.finRange m).map (RefVar.weak (n := n) (s := s) B)).map pos ++ F).length
        ≤ M := by
      simp only [List.length_append, List.length_map, List.length_finRange, lF]; omega
    have e0 := ext_weak (Φ := Ax φ) (d := d) (M := M)
      (Δ := ((List.finRange m).map (RefVar.weak B)).map pos ++ F) hσ (Or.inr (ax5 B))
      (lt_lits _ (by
        intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | rfl | ⟨_, _, rfl⟩ <;> simp [depth]) (by
        simp only [List.length_cons, List.length_map, List.length_finRange]; omega))
      (by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact List.mem_append_right _ (by simp [hF])
        · exact List.mem_append_right _ (by simp [hF])
        · refine List.mem_append_left _ ?_
          rw [List.map_map]
          exact hx) (lt_lits _ dP lP)
    refine ext_bind e0 (fun σ2 h2 _ m2 => ?_) (show 2 + (5 * m + 2) ≤ _ by omega)
    have e1 := ext_elim (Φ := Ax φ) (d := d) (M := M) (C := F) dF
      ((List.finRange m).map (RefVar.weak B))
      (by rw [List.length_map, List.length_finRange, lF]; omega) σ2 h2 (Or.inl m2) dP (by
        intro v hv
        obtain ⟨A, _, rfl⟩ := List.mem_map.1 hv
        obtain ⟨ℓ, hℓ, hv⟩ := ha A
        refine ⟨[neg (enable B), neg (RefVar.weak B A), pos (lit B ℓ)], ?_,
          lt_lits _ (by simp [depth]) (by simp; omega), Or.inr (ax3 hℓ)⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · simp [hF]
        · exact List.mem_cons_self
        · simp only [hF, List.mem_cons]
          refine Or.inr (Or.inr (Or.inr (List.mem_map.2 ⟨_,
            List.mem_map.2 ⟨ℓ.1, List.mem_finRange _, rfl⟩, ?_⟩)))
          rw [hv])
    rw [List.length_map, List.length_finRange] at e1
    refine ext_bind e1 (fun σ3 h3 _ m3 => ?_) le_rfl
    exact ext_weak h3 m3 (lt_lits _ dF (by omega)) (List.Subset.refl _) (lt_lits _ dF (by omega))
  refine ext_bind (derivedC ρ h (List.Subset.refl _)) (fun σ1 h1 _ m1 => ?_)
    (show _ + ((5 * m + 2 + 2) + 5) ≤ Cost n m s by unfold Cost; omega)
  refine ext_bind (weakC σ1 h1) (fun σ2 h2 s2 m2 => ?_) le_rfl
  have dTB : ∀ x ∈ T (m := m) a B, depth x = 0 := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [depth]
    · exact dT x hx
  have lTB : (T (m := m) a B).length = n + 1 := by simp [T, tl_len]
  refine ext_cut (v := derived B) (G := T a B) h2 (A := F) (B := E) (Or.inl m2)
    (Or.inl (s2 m1)) (lt_lits _ dF (by omega)) (lt_lits _ dE (by omega)) ?_ ?_ dTB (by omega)
  · intro x hx
    simp only [hF, T, List.mem_cons] at hx ⊢
    tauto
  · intro x hx
    simp only [hE, T, List.mem_cons] at hx ⊢
    tauto

/-- Pudlák's upper bound for a satisfiable formula, with explicit size. -/
theorem refute (ha : ∀ A, ∃ ℓ ∈ φ A, a ℓ.1 = ℓ.2) :
    ∃ ρ : List (Cedent (RefVar n m s)), IsPKRefutation d (refCNF φ s) ρ ∧
      derivSize ρ ≤ ((s + 1) * Cost n m s + 5 * n + 8) * (Mx n m s + 1) := by
  have hM : Mx n m s = 2 * (n + m + s + 2) + 10 := rfl
  have all : ∀ k ≤ s + 1, Ext d (Mx n m s) (Ax φ) [] (fun σ => ∀ B : Fin (s + 1), B.val < k →
      T a B ∈ σ) (k * Cost n m s) := by
    intro k
    induction k with
    | zero => intro _; exact ext_refl (isPK_nil _ _) (by simp) _
    | succ k ih =>
      intro hk
      refine ext_bind (ih (by omega)) (fun σ hσ _ hp => ?_)
        (show k * Cost n m s + Cost n m s ≤ _ by rw [Nat.add_mul]; omega)
      obtain ⟨F, f1, f2, f3, f4⟩ := block a (d := d) ha ⟨k, by omega⟩ σ hσ
        (fun B' hB' => hp B' hB')
      refine ⟨F, f1, fun B hB => ?_, f3, f4⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hB with h | h
      · exact List.mem_append_left _ (hp B h)
      · have : B = ⟨k, by omega⟩ := Fin.ext h
        rw [this]; exact f2
  have fin : Ext d (Mx n m s) (Ax φ) [] (fun σ => ([] : Cedent (RefVar n m s)) ∈ σ)
      ((s + 1) * Cost n m s + 5 * n + 7) := by
    refine ext_bind (all (s + 1) le_rfl) (fun σ hσ _ hp => ?_)
      (show (s + 1) * Cost n m s + (5 + (5 * n + 2)) ≤ _ by omega)
    set Tl := tl (m := m) a (Fin.last s) with hTl
    have lT : Tl.length = n := tl_len a _
    have dT : ∀ x ∈ Tl, depth x = 0 := tl_d a _
    have c1 := ext_cut (Φ := Ax φ) (d := d) (M := Mx n m s) (v := enable (Fin.last s))
      (G := Tl) (A := [pos (enable (Fin.last s))]) (B := T a (Fin.last s)) hσ
      (Or.inr ax11) (Or.inl (hp _ (by simp))) (lt_lits _ (by simp [depth]) (by simp; omega))
      (lt_lits _ (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp [depth]
        · exact dT x hx) (by simp [T, tl_len]; omega))
      (by simp) (List.Subset.refl _) dT (by omega)
    refine ext_bind c1 (fun σ1 h1 _ m1 => ?_) le_rfl
    have e1 := ext_elim (Φ := Ax φ) (d := d) (M := Mx n m s) (C := []) (by simp)
      (tv (m := m) a (Fin.last s)) (by simp [tv]; omega) σ1 h1
      (Or.inl (by simpa [hTl, tl] using m1)) (by
        simpa [hTl, tl] using dT) (by
        intro v hv
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
        exact ⟨[neg (lit (Fin.last s) (i, a i))], List.Subset.refl _,
          lt_lits _ (by simp [depth]) (by simp; omega), Or.inr (ax10 _)⟩)
    have ltv : (tv (m := m) a (Fin.last s)).length = n := by simp [tv]
    rw [ltv] at e1
    refine ext_bind e1 (fun σ2 h2 _ m2 => ?_) le_rfl
    exact ext_weak h2 m2 (lt_lits _ (by simp) (by simp)) (List.Subset.refl _)
      (lt_lits _ (by simp) (by simp))
  obtain ⟨E, f1, f2, f3, f4⟩ := fin
  simp only [List.nil_append] at f1 f2
  have f5 := isPK_snoc f1 (PKStep.weak [] [] f2 (List.Subset.refl _)) (by simp)
  refine ⟨E ++ [[]], ⟨f5, by simp⟩, ?_⟩
  have sz : ∀ Δ ∈ E ++ [([] : Cedent (RefVar n m s))], 1 + (Δ.map size).sum ≤ Mx n m s + 1 := by
    intro Δ hΔ
    have : Lt (M := Mx n m s) Δ := by
      rcases List.mem_append.1 hΔ with h | h
      · exact f4 _ h
      · simp only [List.mem_singleton] at h; subst h; exact ⟨by simp, by simp⟩
    have h1 := List.sum_le_card_nsmul (Δ.map size) 1 (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      have := this.1 x hx
      cases x with
      | pos v => simp [size]
      | neg v => simp [size]
      | and l => simp [depth] at this
      | or l => simp [depth] at this)
    simp only [List.length_map, smul_eq_mul, mul_one] at h1
    have := this.2
    omega
  unfold derivSize
  have := List.sum_le_card_nsmul ((E ++ [[]]).map fun Γ : Cedent (RefVar n m s) => 1 + (Γ.map size).sum)
    (Mx n m s + 1) (by
      intro z hz
      obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hz
      exact sz Δ hΔ)
  simp only [List.length_map, smul_eq_mul, List.length_append, List.length_singleton] at this
  refine this.trans (Nat.mul_le_mul_right _ ?_)
  omega

theorem upper (d : ℕ) : ∃ C : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)), ¬ Unsat φ →
    ∀ s : ℕ, ∃ ρ : List (Cedent (RefVar n m s)), IsPKRefutation d (refCNF φ s) ρ ∧
      derivSize ρ ≤ (n + m + s + 2) ^ C := by
  refine ⟨20, ?_⟩
  intro n m φ hsat s
  have : ∃ a : Fin n → Bool, ∀ A, ∃ ℓ ∈ φ A, a ℓ.1 = ℓ.2 := by
    unfold Unsat at hsat
    push Not at hsat
    exact hsat
  obtain ⟨a, ha⟩ := this
  obtain ⟨ρ, h1, h2⟩ := refute a (d := d) (s := s) ha
  refine ⟨ρ, h1, h2.trans ?_⟩
  set N := n + m + s + 2 with hN
  have N2 : 2 ≤ N := by omega
  have p2 : N ≤ N ^ 2 := Nat.le_self_pow (by omega) _
  have a1 : 5 + 5 * n + 2 ≤ 7 * N := by omega
  have a2 : (s + 1) * (5 + 5 * n + 2) + 5 * (s + 1) + 4 + 2 ≤ 16 * N ^ 2 := by
    have : (s + 1) * (5 + 5 * n + 2) ≤ N * (7 * N) := Nat.mul_le_mul (by omega) a1
    have e : N * (7 * N) = 7 * N ^ 2 := by ring
    omega
  have a3 : Cost n m s ≤ 40 * N ^ 3 := by
    have : n * ((s + 1) * (5 + 5 * n + 2) + 5 * (s + 1) + 4 + 2) ≤ N * (16 * N ^ 2) :=
      Nat.mul_le_mul (by omega) a2
    have e : N * (16 * N ^ 2) = 16 * N ^ 3 := by ring
    have p3 : N ≤ N ^ 3 := Nat.le_self_pow (by omega) _
    unfold Cost; omega
  have a4 : (s + 1) * Cost n m s + 5 * n + 8 ≤ 60 * N ^ 4 := by
    have : (s + 1) * Cost n m s ≤ N * (40 * N ^ 3) := Nat.mul_le_mul (by omega) a3
    have e : N * (40 * N ^ 3) = 40 * N ^ 4 := by ring
    have p4 : N ≤ N ^ 4 := Nat.le_self_pow (by omega) _
    omega
  have a5 : Mx n m s + 1 ≤ 8 * N := by unfold Mx; omega
  refine (Nat.mul_le_mul a4 a5).trans ?_
  have e : 60 * N ^ 4 * (8 * N) = 480 * N ^ 5 := by ring
  rw [e]
  have : 480 ≤ N ^ 9 := le_trans (by norm_num) (Nat.pow_le_pow_left N2 9)
  refine (Nat.mul_le_mul_right _ this).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end

end RefWPHP.Dev.P51
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.C51
open RefWPHP RefWPHP.Supplement

theorem theorem_5_1 (hW : WPHPHypothesis) : ∀ d : ℕ, PKAutomatable d → CNFSATSubexp := by
  intro d hA
  exact RefWPHP.Supplement.theorem_5_1_algorithm d hA (RefWPHP.Dev.P51.upper d)
    (fun ε h0 h1 k => RefWPHP.Supplement.theorem_4_4 hW d ε h0 h1 k)

end RefWPHP.Dev.C51
end

theorem solution : type_of% @RefWPHP.Dev.C51.theorem_5_1 := @RefWPHP.Dev.C51.theorem_5_1
