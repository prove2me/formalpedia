-- Prove2me | solution 1 for CityOLDC.oldc_depir
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:38:14.82238+00:00
-- url     : https://prove2.me/submissions/c6475a01-da7d-4ac7-a9d6-6a15feb8dea9

import Mathlib
import Definitions.hex_4b.hex_4d.Def_CityOLDC

-- ===== Prob =====
namespace CityOLDC

open Finset

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω' ≃ Ω) (E : Ω → Prop) :
    prob E = prob (fun w => E (e w)) := by
  classical
  unfold prob
  have h1 : (univ.filter E).card = (univ.filter fun w => E (e w)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)).symm
  have h2 : Fintype.card Ω = Fintype.card Ω' := (Fintype.card_congr e).symm
  convert congrArg₂ (fun a b : ℕ => (a : ℝ) / (b : ℝ)) h1 h2 using 3

lemma prob_congr {Ω : Type*} [Fintype Ω] (E E' : Ω → Prop) (h : ∀ w, E w ↔ E' w) :
    prob E = prob E' := by
  have : E = E' := funext fun w => propext (h w)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_filter_le _ _).trans (by simp)

end CityOLDC

-- ===== Bipw =====
namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

section Run

variable {Q R α β : Type}

@[simp] lemma run_ret {S : Type} (O : S → Q → R × S) (a : α) (s : S) :
    (OComp.ret a : OComp Q R α).run O s = (a, s) := rfl

@[simp] lemma run_query {S : Type} (O : S → Q → R × S) (q : Q) (k : R → OComp Q R α) (s : S) :
    (OComp.query q k).run O s = (k (O s q).1).run O (O s q).2 := rfl

lemma run_bind {S : Type} (O : S → Q → R × S) (X : OComp Q R α) (f : α → OComp Q R β) (s : S) :
    (X.bind f).run O s = (f (X.run O s).1).run O (X.run O s).2 := by
  induction X generalizing s with
  | ret a => rfl
  | query q k ih => exact ih _ _

/-- Running against `capOracle B` from a state `≤ B` ends in a state `≤ B`. -/
lemma run_cap_le {ρ : Type} {B N : ℕ} (ans : Q → ρ → R) (r : Fin N → ρ)
    (X : OComp Q (Option R) α) (n : ℕ) (hn : n ≤ B) :
    (X.run (capOracle B ans r) n).2 ≤ B := by
  induction X generalizing n with
  | ret a => exact hn
  | query q k ih =>
    simp only [run_query, capOracle]
    split_ifs with h
    · exact ih _ _ h.1
    · exact ih _ _ hn

/-- `capT B` run against a larger budget mirrors a direct run against budget `B`. -/
lemma run_capT {ρ : Type} {B : ℕ} (ans : Q → ρ → R) (r : Fin (B + 1) → ρ)
    (X : OComp Q (Option R) α) (n : ℕ) :
    (capT B n X).run (capOracle (B + 1) ans r) n =
      (((X.run (capOracle B ans r) n).1, (X.run (capOracle B ans r) n).2),
        (X.run (capOracle B ans r) n).2) := by
  induction X generalizing n with
  | ret a => rfl
  | query q k ih =>
    by_cases h : n < B
    · have h1 : n < B + 1 ∧ n < B + 1 := ⟨by omega, by omega⟩
      have h2 : n < B ∧ n < B + 1 := ⟨h, by omega⟩
      simp only [capT, if_pos h, run_query, capOracle, dif_pos h1, dif_pos h2]
      exact ih _ _
    · have h2 : ¬ (n < B ∧ n < B + 1) := fun h' => h h'.1
      simp only [capT, if_neg h, run_query, capOracle, dif_neg h2]
      exact ih _ _

end Run

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

lemma red_generic {I P ρ : Type} {q B : ℕ} (ans : I → ρ → Fin q → P)
    (X : OComp I (Option (Fin q → P)) (I × I × ((Fin q → P) → OComp I (Option (Fin q → P)) Bool)))
    (r : Fin (B + 1) → ρ) (c : Bool)
    (g : (I × I × ((Fin q → P) → OComp I (Option (Fin q → P)) Bool)) × ℕ →
      Option (Fin q → P) → OComp I (Option (Fin q → P)) Bool)
    (hg : ∀ p y, g p (some y) = p.1.2.2 y) :
    (((capT B 0 X).bind fun p =>
        OComp.query (if c then p.1.2.1 else p.1.1) (g p)).run (capOracle (B + 1) ans r) 0).1 =
      ((X.run (capOracle B ans r) 0).1.2.2
        (ans (if c then (X.run (capOracle B ans r) 0).1.2.1 else (X.run (capOracle B ans r) 0).1.1)
          (r ⟨min (X.run (capOracle B ans r) 0).2 B, Nat.lt_succ_of_le (min_le_right _ _)⟩))
        |>.run (capOracle (B + 1) ans r) (min (X.run (capOracle B ans r) 0).2 B + 1)).1 := by
  have hle := run_cap_le (B := B) ans r X 0 (Nat.zero_le _)
  rw [run_bind, run_capT]
  revert hle
  generalize X.run (capOracle B ans r) 0 = p
  obtain ⟨⟨i0, i1, cont⟩, n⟩ := p
  intro hle
  simp only at hle
  have h1 : n < B + 1 ∧ n < B + 1 := ⟨by omega, by omega⟩
  simp only [run_query, capOracle, dif_pos h1, hg]
  simp only [min_eq_left hle]

lemma conj_real_eq (m d e D B : ℕ) (c : Bool) (A : OLDCAdv (Fin m → F) (Fin m → F) (D + 1))
    (w : A.Ω × Equiv.Perm (Fin m → F) × (Fin (B + 1) → RMCoins F m e D)) :
    (((conjRed F m D B c A).comp w.1).run (capOracle (B + 1) (samp0 F w.2.1) w.2.2) 0).1 =
      oldcGame (rmOLDC F m d e D) B A c w :=
  red_generic (samp0 F w.2.1) (A.run w.1) w.2.2 c _ (fun _ _ => rfl)

lemma conj_rand_eq (m D B : ℕ) (A : OLDCAdv (Fin m → F) (Fin m → F) (D + 1))
    (w : A.Ω × (Fin (B + 1) → Fin (D + 1) → Fin m → F)) :
    ((conjRed F m D B false A).comp w.1).run
        (capOracle (B + 1) (fun (_ : Fin m → F) (u : Fin (D + 1) → Fin m → F) => u) w.2) 0 =
      ((conjRed F m D B true A).comp w.1).run
        (capOracle (B + 1) (fun (_ : Fin m → F) (u : Fin (D + 1) → Fin m → F) => u) w.2) 0 := by
  simp only [conjRed]
  rw [run_bind, run_bind]
  simp only [run_query, capOracle]

theorem bipw_secure' (m d e D B : ℕ)
    (A : OLDCAdv (Fin m → F) (Fin m → F) (D + 1)) :
    advOLDC (rmOLDC F m d e D) B A ≤
      advConj F m e D (B + 1) (conjRed F m D B false A) +
        advConj F m e D (B + 1) (conjRed F m D B true A) := by
  have e0 : ∀ c : Bool,
      prob (fun w : A.Ω × Equiv.Perm (Fin m → F) × (Fin (B + 1) → RMCoins F m e D) =>
        (((conjRed F m D B c A).comp w.1).run
          (capOracle (B + 1) (samp0 F w.2.1) w.2.2) 0).1 = true) =
      prob (fun w : A.Ω × (rmOLDC F m d e D).K × (Fin (B + 1) → (rmOLDC F m d e D).ρ) =>
        oldcGame (rmOLDC F m d e D) B A c w = true) := by
    intro c
    congr 1
    funext w
    rw [conj_real_eq F m d e D B c A w]
  have e1 :
      prob (fun w : (conjRed F m D B false A).Ω × (Fin (B + 1) → Fin (D + 1) → Fin m → F) =>
        (((conjRed F m D B false A).comp w.1).run
          (capOracle (B + 1) (fun (_ : Fin m → F) (u : Fin (D + 1) → Fin m → F) => u) w.2)
            0).1 = true) =
      prob (fun w : (conjRed F m D B true A).Ω × (Fin (B + 1) → Fin (D + 1) → Fin m → F) =>
        (((conjRed F m D B true A).comp w.1).run
          (capOracle (B + 1) (fun (_ : Fin m → F) (u : Fin (D + 1) → Fin m → F) => u) w.2)
            0).1 = true) := by
    congr 1
    funext w
    rw [conj_rand_eq F m D B A w]
  unfold advOLDC advConj
  rw [← e0 false, ← e0 true]
  rw [e1]
  set a := prob (fun w : A.Ω × Equiv.Perm (Fin m → F) × (Fin (B + 1) → RMCoins F m e D) =>
        (((conjRed F m D B false A).comp w.1).run
          (capOracle (B + 1) (samp0 F w.2.1) w.2.2) 0).1 = true)
  set b := prob (fun w : A.Ω × Equiv.Perm (Fin m → F) × (Fin (B + 1) → RMCoins F m e D) =>
        (((conjRed F m D B true A).comp w.1).run
          (capOracle (B + 1) (samp0 F w.2.1) w.2.2) 0).1 = true)
  set u := prob (fun w : (conjRed F m D B true A).Ω × (Fin (B + 1) → Fin (D + 1) → Fin m → F) =>
        (((conjRed F m D B true A).comp w.1).run
          (capOracle (B + 1) (fun (_ : Fin m → F) (u : Fin (D + 1) → Fin m → F) => u) w.2)
            0).1 = true)
  calc |a - b| = |(a - u) - (b - u)| := by ring_nf
    _ ≤ |a - u| + |b - u| := abs_sub _ _

end CityOLDC

-- ===== Depir =====
namespace CityOLDC

open Finset

set_option linter.unusedSectionVars false

lemma run_queryAll {Q R ρ : Type} {N : ℕ} (cap : ℕ) (ans : Q → ρ → R) (r : Fin N → ρ) :
    ∀ (n : ℕ) (js : Fin n → Q) (s : ℕ) (h : s + n ≤ cap) (h' : s + n ≤ N),
      (queryAll n js).run (capOracle cap ans r) s =
        (fun l => some (ans (js l) (r ⟨s + l, by omega⟩)), s + n)
  | 0, js, s, _, _ => by
    simp only [queryAll, run_ret, Nat.add_zero, Prod.mk.injEq, and_true]
    funext l; exact l.elim0
  | n + 1, js, s, h, h' => by
    have hs : s < cap ∧ s < N := ⟨by omega, by omega⟩
    simp only [queryAll, run_query, capOracle, dif_pos hs]
    rw [run_bind, run_queryAll cap ans r n (fun i => js i.succ) (s + 1) (by omega) (by omega)]
    simp only [run_ret, Prod.mk.injEq]
    refine ⟨?_, by omega⟩
    funext l
    refine Fin.cases ?_ (fun i => ?_) l
    · simp
    · simp only [Fin.cons_succ, Fin.val_succ]
      have : (⟨s + 1 + (i : ℕ), by omega⟩ : Fin N) = ⟨s + ((i : ℕ) + 1), by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [this]

theorem oldc_depir' (S : OLDC) (E : SKE S.Sym) (γ₀ : S.Sym) {L : ℕ} (x : S.Msg)
    (js : Fin L → S.Idx) (i₀ i₁ : S.Idx) (A : PDist S.Pos E.C S.q L) :
    advPD (compile S E) x js i₀ i₁ A ≤
      advSKE E γ₀ (skeRed S E x js i₀ A) + advSKE E γ₀ (skeRed S E x js i₁ A) +
        advOLDC S L (oldcRed S E γ₀ js i₀ i₁ A) := by
  -- real worlds
  have hreal : ∀ i : S.Idx,
      prob (fun w : A.Ω × (S.K × E.Ke) × (S.Pos → E.ρe) × (Fin L → S.ρ) × S.ρ =>
        A.guess w.1 ((compile S E).prep w.2.1 x w.2.2.1)
          (fun l => (compile S E).query w.2.1 (js l) (w.2.2.2.1 l))
          ((compile S E).query w.2.1 i w.2.2.2.2) = true) =
      prob (fun w : (skeRed S E x js i A).Ω × E.Ke × (S.Pos → E.ρe) =>
        (skeRed S E x js i A).guess w.1
          (fun p => E.enc w.2.1 ((skeRed S E x js i A).msgs w.1 p) (w.2.2 p)) = true) := by
    intro i
    let e : ((A.Ω × S.K × (Fin L → S.ρ) × S.ρ) × E.Ke × (S.Pos → E.ρe)) ≃
        (A.Ω × (S.K × E.Ke) × (S.Pos → E.ρe) × (Fin L → S.ρ) × S.ρ) :=
      { toFun := fun w => (w.1.1, (w.1.2.1, w.2.1), w.2.2, w.1.2.2.1, w.1.2.2.2)
        invFun := fun w => ((w.1, w.2.1.1, w.2.2.2.1, w.2.2.2.2), w.2.1.2, w.2.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [prob_equiv e]
    rfl
  -- zero worlds
  have hzero : ∀ b : Bool,
      prob (fun w : (skeRed S E x js (if b then i₁ else i₀) A).Ω × E.Ke × (S.Pos → E.ρe) =>
        (skeRed S E x js (if b then i₁ else i₀) A).guess w.1
          (fun p => E.enc w.2.1 γ₀ (w.2.2 p)) = true) =
      prob (fun w : (oldcRed S E γ₀ js i₀ i₁ A).Ω × S.K × (Fin (L + 1) → S.ρ) =>
        oldcGame S L (oldcRed S E γ₀ js i₀ i₁ A) b w = true) := by
    intro b
    let e : ((A.Ω × E.Ke × (S.Pos → E.ρe)) × S.K × (Fin (L + 1) → S.ρ)) ≃
        ((A.Ω × S.K × (Fin L → S.ρ) × S.ρ) × E.Ke × (S.Pos → E.ρe)) :=
      { toFun := fun w => ((w.1.1, w.2.1, fun l => w.2.2 l.castSucc, w.2.2 (Fin.last L)),
          w.1.2.1, w.1.2.2)
        invFun := fun w => ((w.1.1, w.2.1, w.2.2), w.1.2.1, Fin.snoc w.1.2.2.1 w.1.2.2.2)
        left_inv := fun w => by
          obtain ⟨a, k, r⟩ := w
          simp only [Prod.mk.injEq, true_and]
          funext l
          refine Fin.lastCases ?_ (fun i => ?_) l <;> simp
        right_inv := fun w => by simp }
    refine (prob_equiv e _).trans ?_
    apply prob_congr
    intro w
    simp only [oldcGame, oldcRed, skeRed, e, Equiv.coe_fn_mk]
    simp only [run_bind, run_queryAll L _ w.2.2 L js 0 (by omega) (by omega), run_ret,
      Nat.zero_add, min_self]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, Option.getD_some] <;>
      exact Iff.rfl
  unfold advPD advSKE advOLDC
  rw [hreal i₀, hreal i₁]
  have h0 : prob (fun w : (skeRed S E x js i₀ A).Ω × E.Ke × (S.Pos → E.ρe) =>
        (skeRed S E x js i₀ A).guess w.1 (fun p => E.enc w.2.1 γ₀ (w.2.2 p)) = true) =
      prob (fun w : (oldcRed S E γ₀ js i₀ i₁ A).Ω × S.K × (Fin (L + 1) → S.ρ) =>
        oldcGame S L (oldcRed S E γ₀ js i₀ i₁ A) false w = true) := hzero false
  have h1 : prob (fun w : (skeRed S E x js i₁ A).Ω × E.Ke × (S.Pos → E.ρe) =>
        (skeRed S E x js i₁ A).guess w.1 (fun p => E.enc w.2.1 γ₀ (w.2.2 p)) = true) =
      prob (fun w : (oldcRed S E γ₀ js i₀ i₁ A).Ω × S.K × (Fin (L + 1) → S.ρ) =>
        oldcGame S L (oldcRed S E γ₀ js i₀ i₁ A) true w = true) := hzero true
  rw [← h0, ← h1]
  set R0 := prob (fun w : (skeRed S E x js i₀ A).Ω × E.Ke × (S.Pos → E.ρe) =>
        (skeRed S E x js i₀ A).guess w.1
          (fun p => E.enc w.2.1 ((skeRed S E x js i₀ A).msgs w.1 p) (w.2.2 p)) = true)
  set R1 := prob (fun w : (skeRed S E x js i₁ A).Ω × E.Ke × (S.Pos → E.ρe) =>
        (skeRed S E x js i₁ A).guess w.1
          (fun p => E.enc w.2.1 ((skeRed S E x js i₁ A).msgs w.1 p) (w.2.2 p)) = true)
  set Z0 := prob (fun w : (skeRed S E x js i₀ A).Ω × E.Ke × (S.Pos → E.ρe) =>
        (skeRed S E x js i₀ A).guess w.1 (fun p => E.enc w.2.1 γ₀ (w.2.2 p)) = true)
  set Z1 := prob (fun w : (skeRed S E x js i₁ A).Ω × E.Ke × (S.Pos → E.ρe) =>
        (skeRed S E x js i₁ A).guess w.1 (fun p => E.enc w.2.1 γ₀ (w.2.2 p)) = true)
  calc |R0 - R1| = |(R0 - Z0) + (Z0 - Z1) - (R1 - Z1)| := by ring_nf
    _ ≤ |R0 - Z0| + |Z0 - Z1| + |R1 - Z1| := by
        have := abs_sub (R0 - Z0 + (Z0 - Z1)) (R1 - Z1)
        have := abs_add_le (R0 - Z0) (Z0 - Z1)
        linarith
    _ = |R0 - Z0| + |R1 - Z1| + |Z0 - Z1| := by ring

end CityOLDC

open CityOLDC in
theorem solution (S : OLDC) (E : SKE S.Sym) (γ₀ : S.Sym) {L : ℕ} (x : S.Msg)
    (js : Fin L → S.Idx) (i₀ i₁ : S.Idx) (A : PDist S.Pos E.C S.q L) :
    advPD (compile S E) x js i₀ i₁ A ≤
      advSKE E γ₀ (skeRed S E x js i₀ A) + advSKE E γ₀ (skeRed S E x js i₁ A) +
        advOLDC S L (oldcRed S E γ₀ js i₀ i₁ A) :=
  CityOLDC.oldc_depir' S E γ₀ x js i₀ i₁ A
