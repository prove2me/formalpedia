-- Prove2me | solution 1 for GroupIsoDepth.LowerBounds.theorem_5_2_aut_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T15:14:02.556389+00:00
-- url     : https://prove2.me/submissions/d85edbfe-3e50-4d2c-93b5-512d96c38ad7

import Mathlib
import Definitions.hex_5b.hex_b3.Def_GroupIsoDepth_LowerBounds_CayleyTables

/-!
Informal proof.
(a) Generators. For a subgroup `H < G` pick `g ∉ H`; `H' = H ⊔ ⟨g⟩` strictly contains `H` and
`|H|` divides `|H'|`, so `|H'| ≥ 2|H|`. Induction on `|G| - |H|` gives a finset `S` with
`closure S ⊔ H = ⊤` and `2^{|S|}·|H| ≤ |G|`; at `H = ⊥`, `closure S = ⊤` and `2^{|S|} ≤ n`, so
`|S| ≤ log₂ n`. An automorphism is determined by its values on `S`, so `#Aut ≤ n^{|S|} ≤ n^{log₂ n}`.
(b) Labellings. Each `e : Fin n ≃ G` gives the table `e⁻¹(e a · e b)`, written in binary with
`⌈log₂ n⌉` bits (labels are `< n ≤ 2^{⌈log₂ n⌉}`). If `s` and `e` give the same table, then
`e ∘ s⁻¹` is an automorphism. Fix a labelling `rep t` for each table `t`; then
`e ↦ (table of e, e ∘ (rep t)⁻¹)` is injective, so `n! ≤ #tables · #Aut`, and with (a)
`n!/n^{log₂ n} ≤ n!/#Aut ≤ #tables`.
-/

open GroupIsoDepth.LowerBounds

section
universe u

theorem gen_aux (G : Type u) [Group G] [Finite G] : ∀ k (H : Subgroup G),
    Nat.card G - Nat.card H = k → ∃ S : Finset G,
      Subgroup.closure (S : Set G) ⊔ H = ⊤ ∧ 2 ^ S.card * Nat.card H ≤ Nat.card G := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro H hk
  by_cases hH : H = ⊤
  · subst hH
    exact ⟨∅, by simp, by simp⟩
  · obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
      by_contra hc
      exact hH (eq_top_iff.2 fun x _ => not_not.1 fun h => hc ⟨x, h⟩)
    set H' := H ⊔ Subgroup.zpowers g with hH'
    have hle : H ≤ H' := le_sup_left
    have hgH' : g ∈ H' := le_sup_right (a := H) (Subgroup.mem_zpowers g)
    have hdvd : Nat.card H ∣ Nat.card H' := Subgroup.card_dvd_of_le hle
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hpos' : 0 < Nat.card H' := Nat.card_pos
    have hne : Nat.card H ≠ Nat.card H' := by
      intro he
      exact hg ((Subgroup.eq_of_le_of_card_ge hle he.symm.le) ▸ hgH')
    have h2 : 2 * Nat.card H ≤ Nat.card H' := by
      obtain ⟨c, hc⟩ := hdvd
      rcases c with _ | _ | c
      · omega
      · simp at hc; omega
      · rw [hc]; nlinarith
    have hG' : Nat.card H' ≤ Nat.card G := Subgroup.card_le_card_group H'
    obtain ⟨S', hS', hc'⟩ := ih (Nat.card G - Nat.card H') (by omega) H' rfl
    refine ⟨insert g S', ?_, ?_⟩
    · rw [eq_top_iff, ← hS']
      apply sup_le
      · exact le_sup_of_le_left (Subgroup.closure_mono (by simp))
      · rw [hH']
        apply sup_le le_sup_right
        apply le_sup_of_le_left
        rw [Subgroup.zpowers_le]
        exact Subgroup.subset_closure (by simp)
    · have hcard := Finset.card_insert_le g S'
      calc 2 ^ (insert g S').card * Nat.card H ≤ 2 ^ (S'.card + 1) * Nat.card H :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hcard)
        _ = 2 ^ S'.card * (2 * Nat.card H) := by ring
        _ ≤ 2 ^ S'.card * Nat.card H' := Nat.mul_le_mul_left _ h2
        _ ≤ Nat.card G := hc'

theorem aut_le (G : Type u) [Group G] [Fintype G] :
    (Nat.card (G ≃* G) : ℝ) ≤ (Fintype.card G : ℝ) ^ Real.logb 2 (Fintype.card G) := by
  classical
  rw [← Nat.card_eq_fintype_card]
  obtain ⟨S, hS, hc⟩ := gen_aux G _ ⊥ rfl
  simp only [Subgroup.card_bot, mul_one, sup_bot_eq] at hc hS
  have hinj : Function.Injective (fun φ : G ≃* G => fun s : S => φ s) := by
    intro φ ψ h
    have : φ.toMonoidHom = ψ.toMonoidHom :=
      MonoidHom.eq_of_eqOn_dense hS fun x hx => congrFun h ⟨x, hx⟩
    ext x
    exact DFunLike.congr_fun this x
  have h1 : Nat.card (G ≃* G) ≤ Nat.card G ^ S.card := by
    have := Nat.card_le_card_of_injective _ hinj
    have hS : Nat.card S = S.card := by simp
    rwa [Nat.card_fun, hS] at this
  have hn : (1 : ℝ) ≤ Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (S.card : ℝ) ≤ Real.logb 2 (Nat.card G) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]
    exact_mod_cast hc
  calc (Nat.card (G ≃* G) : ℝ) ≤ (Nat.card G : ℝ) ^ (S.card : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast h1
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn hk

theorem sum_testBit (L : ℕ) : ∀ m : ℕ, m < 2 ^ L →
    ∑ b : Fin L, (if m.testBit b then 2 ^ (b : ℕ) else 0) = m := by
  induction L with
  | zero => intro m hm; simp at hm; simp [hm]
  | succ L ih =>
    intro m hm
    rw [Fin.sum_univ_succ]
    have h2 : m / 2 < 2 ^ L := by rw [pow_succ] at hm; omega
    have key : ∑ b : Fin L, (if m.testBit ((b.succ : Fin (L + 1)) : ℕ) then 2 ^ ((b.succ : Fin (L + 1)) : ℕ) else 0)
        = 2 * ∑ b : Fin L, (if (m / 2).testBit b then 2 ^ (b : ℕ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.val_succ, Nat.testBit_succ, pow_succ]
      split_ifs <;> ring
    rw [key, ih _ h2]
    simp only [Fin.val_zero, Nat.testBit_zero, pow_zero]
    split_ifs with h <;> simp at h <;> omega

theorem tables_bound (n : ℕ) (G : Type u) [Group G] [Fintype G] (hG : Fintype.card G = n) :
    (n.factorial : ℝ) / (n : ℝ) ^ Real.logb 2 n ≤
      (Nat.card {x : TableVar n → Bool // RepresentsGroup x G} : ℝ) := by
  classical
  let e0 : Fin n ≃ G := (Fintype.equivFinOfCardEq hG).symm
  let tab : (Fin n ≃ G) → TableVar n → Bool := fun e v =>
    ((e.symm (e v.1 * e v.2.1) : Fin n) : ℕ).testBit v.2.2
  have htab : ∀ e a b, entry (tab e) a b = ((e.symm (e a * e b) : Fin n) : ℕ) := by
    intro e a b
    unfold entry
    exact sum_testBit (Nat.clog 2 n) ((e.symm (e a * e b) : Fin n) : ℕ) (lt_of_lt_of_le (Fin.is_lt _) (Nat.le_pow_clog (by norm_num) n))
  let Rep := {x : TableVar n → Bool // RepresentsGroup x G}
  let Φ : (Fin n ≃ G) → Rep := fun e => ⟨tab e, e, htab e⟩
  let rep : Rep → (Fin n ≃ G) := fun t => t.2.choose
  have hrep : ∀ t : Rep, ∀ a b, entry t.1 a b = (((rep t).symm (rep t a * rep t b) : Fin n) : ℕ) :=
    fun t => t.2.choose_spec
  let C : (Fin n ≃ G) → (Fin n ≃ G) → Prop := fun s e =>
    ∀ a b, s.symm (s a * s b) = e.symm (e a * e b)
  have hmul : ∀ s e, C s e → ∀ g h : G, (s.symm.trans e) (g * h) = (s.symm.trans e) g * (s.symm.trans e) h := by
    intro s e hC g h
    simp only [Equiv.trans_apply]
    have := hC (s.symm g) (s.symm h)
    simp only [Equiv.apply_symm_apply] at this
    rw [this, Equiv.apply_symm_apply]
  let aut : (Fin n ≃ G) → (Fin n ≃ G) → (G ≃* G) := fun s e =>
    if hC : C s e then { s.symm.trans e with map_mul' := hmul s e hC } else 1
  have hC : ∀ e, C (rep (Φ e)) e := by
    intro e a b
    apply Fin.ext
    rw [← hrep (Φ e) a b]
    exact htab e a b
  let Ψ : (Fin n ≃ G) → Rep × (G ≃* G) := fun e => (Φ e, aut (rep (Φ e)) e)
  have hΨ : Function.Injective Ψ := by
    intro e1 e2 h
    simp only [Ψ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hC1 : C (rep (Φ e2)) e1 := h1 ▸ hC e1
    rw [h1] at h2
    simp only [aut, dif_pos hC1, dif_pos (hC e2)] at h2
    ext a
    have := DFunLike.congr_fun h2 (rep (Φ e2) a)
    simpa using this
  have hcount : n.factorial ≤ Nat.card Rep * Nat.card (G ≃* G) := by
    have := Nat.card_le_card_of_injective Ψ hΨ
    rw [Nat.card_prod] at this
    have hfac : Nat.card (Fin n ≃ G) = n.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_equiv e0, Fintype.card_fin]
    omega
  have hA := aut_le G
  rw [hG] at hA
  have hApos : (0 : ℝ) < Nat.card (G ≃* G) := by exact_mod_cast Nat.card_pos
  calc (n.factorial : ℝ) / (n : ℝ) ^ Real.logb 2 n ≤ (n.factorial : ℝ) / Nat.card (G ≃* G) :=
        div_le_div_of_nonneg_left (by positivity) hApos hA
    _ ≤ Nat.card Rep := by
        rw [div_le_iff₀ hApos]; exact_mod_cast hcount

theorem solution :
    (∀ (G : Type u) [Group G] [Fintype G],
      (Nat.card (G ≃* G) : ℝ) ≤ (Fintype.card G : ℝ) ^ Real.logb 2 (Fintype.card G)) ∧
    (∀ (n : ℕ) (G : Type u) [Group G] [Fintype G], Fintype.card G = n →
      (n.factorial : ℝ) / (n : ℝ) ^ Real.logb 2 n ≤
        (Nat.card {x : TableVar n → Bool // RepresentsGroup x G} : ℝ)) :=
  ⟨fun G _ _ => aut_le G, fun n G _ _ hG => tables_bound n G hG⟩

end
