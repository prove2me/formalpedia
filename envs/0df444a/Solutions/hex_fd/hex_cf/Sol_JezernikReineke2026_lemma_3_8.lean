-- Prove2me | solution 1 for JezernikReineke2026.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:54:35.589062+00:00
-- url     : https://prove2.me/submissions/b3a21e15-484d-4989-9a1d-42a49e606905

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

open JezernikReineke2026
open Module Filter Topology

namespace JR8

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

lemma step_aux {U L : Submodule F (Fin n → F)} (h : U < L) :
    ∃ v ∈ L, v ∉ U ∧ finrank F ↥(U ⊔ F ∙ v) = finrank F U + 1 := by
  obtain ⟨v, hvL, hvU⟩ := SetLike.exists_of_lt h
  refine ⟨v, hvL, hvU, ?_⟩
  have hv0 : v ≠ 0 := fun h0 => hvU (h0 ▸ U.zero_mem)
  have hdisj : Disjoint U (F ∙ v) := (Submodule.disjoint_span_singleton' hv0).mpr hvU
  have := Submodule.finrank_sup_add_finrank_inf_eq U (F ∙ v)
  rw [hdisj.eq_bot, finrank_bot, finrank_span_singleton hv0] at this
  omega

lemma exists_sub_aux (L : Submodule F (Fin n → F)) :
    ∀ j, j ≤ finrank F L → ∃ U ≤ L, finrank F U = j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨⊥, bot_le, finrank_bot _ _⟩
  | succ j ih =>
    intro hj
    obtain ⟨U, hUL, hU⟩ := ih (by omega)
    have hlt : U < L := lt_of_le_of_ne hUL (by rintro rfl; omega)
    obtain ⟨v, hvL, -, hfin⟩ := step_aux hlt
    exact ⟨U ⊔ F ∙ v, sup_le hUL ((Submodule.span_singleton_le_iff_mem _ _).mpr hvL),
      by rw [hfin, hU]⟩

lemma subrep_iff {k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (U W : Submodule F (Fin n → F)) :
    IsSubrep F T U W ↔ U ≤ LW F T W := by
  simp only [IsSubrep, LW, le_inf_iff, le_iInf_iff, Submodule.map_le_iff_le_comap]


noncomputable def vecs (m : ℕ) (V : Submodule F (Fin n → F)) : Fin m → (Fin n → F) :=
  fun i => if h : finrank F V = m then ((Module.finBasisOfFinrankEq F V h) i : Fin n → F) else 0

omit [Fintype F] [DecidableEq F] in
lemma span_vecs (m : ℕ) (V : Submodule F (Fin n → F)) (h : finrank F V = m) :
    Submodule.span F (Set.range (vecs m V)) = V := by
  have : vecs m V = V.subtype ∘ (Module.finBasisOfFinrankEq F V h) := by
    funext i; simp [vecs, h]
  rw [this, Set.range_comp, Submodule.span_image, Module.Basis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

lemma card_units_aux : Nat.card {c : F // c ≠ 0} = Fintype.card F - 1 := by
  rw [Nat.card_eq_fintype_card]; simp [Fintype.card_subtype_compl]

lemma card_vec_aux (m : ℕ) : Nat.card {w : Fin m → F // w ≠ 0} = Fintype.card F ^ m - 1 := by
  rw [Nat.card_eq_fintype_card]; simp [Fintype.card_subtype_compl]

abbrev SubT {k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (d e : ℕ) :=
  {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
    finrank F p.1 = d ∧ finrank F p.2 = e ∧ IsSubrep F T p.1 p.2}

lemma part2 {k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (d r : ℕ) :
    Nat.card {a : SubT T d (d + r) // a.1.1 ≠ LW F T a.1.2} * (Fintype.card F - 1) ≤
      numSubreps F T (d + 1) (d + r) * (Fintype.card F ^ (d + 1) - 1) := by
  let D := {a : SubT T d (d + r) // a.1.1 ≠ LW F T a.1.2}
  have hex : ∀ a : D, ∃ v ∈ LW F T a.1.1.2,
      v ∉ a.1.1.1 ∧ finrank F ↥(a.1.1.1 ⊔ F ∙ v) = d + 1 ∧
      ∃ f : Module.Dual F (Fin n → F), f v ≠ 0 ∧ ∀ u ∈ a.1.1.1, f u = 0 := by
    intro a
    have hle : a.1.1.1 ≤ LW F T a.1.1.2 := (subrep_iff T _ _).mp a.1.2.2.2
    obtain ⟨v, hvL, hvU, hfin⟩ := step_aux (lt_of_le_of_ne hle a.2)
    obtain ⟨f, hfv, hfU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvU inferInstance
    refine ⟨v, hvL, hvU, by rw [hfin, a.1.2.1], f, hfv, fun u hu => ?_⟩
    have : f u ∈ Submodule.map f a.1.1.1 := Submodule.mem_map_of_mem hu
    rw [hfU] at this
    simpa using this
  choose v hvL hvU hfin f hfv hfU using hex
  let Vf : D → Submodule F (Fin n → F) := fun a => a.1.1.1 ⊔ F ∙ v a
  have hVsub : ∀ a : D, Vf a ≤ LW F T a.1.1.2 := fun a =>
    sup_le ((subrep_iff T _ _).mp a.1.2.2.2) ((Submodule.span_singleton_le_iff_mem _ _).mpr (hvL a))
  have hvV : ∀ a : D, v a ∈ Vf a := fun a =>
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  -- kernel characterisation
  have hker : ∀ a : D, ∀ x ∈ Vf a, f a x = 0 → x ∈ a.1.1.1 := by
    intro a x hx hfx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_add, hfU a y hy, zero_add, map_smul, smul_eq_mul] at hfx
    rcases mul_eq_zero.mp hfx with h0 | h0
    · rw [h0, zero_smul, add_zero]; exact hy
    · exact absurd h0 (hfv a)
  have hspan : ∀ a : D, Submodule.span F (Set.range (vecs (d + 1) (Vf a))) = Vf a :=
    fun a => span_vecs (d + 1) (Vf a) (hfin a)
  have heqOn : ∀ (V : Submodule F (Fin n → F)) (g g' : Module.Dual F (Fin n → F)),
      Submodule.span F (Set.range (vecs (d + 1) V)) = V →
      (∀ i, g (vecs (d + 1) V i) = g' (vecs (d + 1) V i)) → ∀ x ∈ V, g x = g' x := by
    intro V g g' hV hi x hx
    rw [← hV] at hx
    exact LinearMap.eqOn_span' (fun y hy => by obtain ⟨i, rfl⟩ := hy; exact hi i) hx
  let Φ : D × {c : F // c ≠ 0} → SubT T (d + 1) (d + r) × {w : Fin (d + 1) → F // w ≠ 0} :=
    fun x => (⟨(Vf x.1, x.1.1.1.2), hfin x.1, x.1.1.2.2.1, (subrep_iff T _ _).mpr (hVsub x.1)⟩,
      ⟨fun i => x.2.1 * f x.1 (vecs (d + 1) (Vf x.1) i), by
        intro h0
        have h1 := heqOn (Vf x.1) ((x.2.1) • f x.1) 0 (hspan x.1)
          (fun i => by simpa using congrFun h0 i) (v x.1) (hvV x.1)
        simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
          mul_eq_zero] at h1
        rcases h1 with h1 | h1
        · exact x.2.2 h1
        · exact hfv x.1 h1⟩)
  have hinj : Function.Injective Φ := by
    rintro ⟨a, c⟩ ⟨a', c'⟩ hΦ
    simp only [Φ, Prod.mk.injEq, Subtype.mk.injEq] at hΦ
    obtain ⟨⟨hV, hW⟩, hw⟩ := hΦ
    have hagree : ∀ x ∈ Vf a, c.1 * f a x = c'.1 * f a' x := by
      have := heqOn (Vf a) (c.1 • f a) (c'.1 • f a') (hspan a) (fun i => by
        have := congrFun hw i
        rw [hV] at this ⊢
        simpa using this)
      simpa using this
    have hU : a.1.1.1 = a'.1.1.1 := by
      ext x
      constructor
      · intro hx
        have hxV : x ∈ Vf a := Submodule.mem_sup_left hx
        have h1 := hagree x hxV
        rw [hfU a x hx, mul_zero] at h1
        have h2 : f a' x = 0 := by
          rcases mul_eq_zero.mp h1.symm with h | h
          · exact absurd h c'.2
          · exact h
        exact hker a' x (hV ▸ hxV) h2
      · intro hx
        have hxV : x ∈ Vf a := hV ▸ Submodule.mem_sup_left hx
        have h1 := hagree x hxV
        rw [hfU a' x hx, mul_zero] at h1
        have h2 : f a x = 0 := by
          rcases mul_eq_zero.mp h1 with h | h
          · exact absurd h c.2
          · exact h
        exact hker a x hxV h2
    have haa : a = a' := Subtype.ext (Subtype.ext (Prod.ext hU hW))
    subst haa
    have h1 := hagree (v a) (hvV a)
    have hc : c.1 = c'.1 := mul_right_cancel₀ (hfv a) h1
    rw [Subtype.ext hc]
  have := Nat.card_le_card_of_injective Φ hinj
  rw [Nat.card_prod, Nat.card_prod, card_units_aux, card_vec_aux] at this
  exact this


lemma part1 {k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (d r : ℕ) :
    numSubreps F T d (d + r) ≤
      numWitnesses F T d r + Nat.card {a : SubT T d (d + r) // a.1.1 ≠ LW F T a.1.2} := by
  classical
  let G : SubT T d (d + r) →
      {W : Submodule F (Fin n → F) // finrank F W = d + r ∧ d ≤ finrank F (LW F T W)} ⊕
        {a : SubT T d (d + r) // a.1.1 ≠ LW F T a.1.2} :=
    fun a => if h : a.1.1 = LW F T a.1.2 then Sum.inl ⟨a.1.2, a.2.2.1, by rw [← h, a.2.1]⟩
      else Sum.inr ⟨a, h⟩
  have hG : Function.Injective G := by
    intro a b hab
    by_cases ha : a.1.1 = LW F T a.1.2 <;> by_cases hb : b.1.1 = LW F T b.1.2 <;>
      simp only [G, ha, hb, dif_pos, dif_neg, not_false_eq_true, reduceCtorEq,
        Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at hab
    · exact Subtype.ext (Prod.ext (by rw [ha, hb, hab]) hab)
    · exact hab
  have := Nat.card_le_card_of_injective G hG
  rwa [Nat.card_sum] at this

lemma part0 {k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (d r : ℕ) :
    numWitnesses F T d r ≤ numSubreps F T d (d + r) := by
  have hex : ∀ W : {W : Submodule F (Fin n → F) // finrank F W = d + r ∧
      d ≤ finrank F (LW F T W)}, ∃ U ≤ LW F T W.1, finrank F U = d :=
    fun W => exists_sub_aux _ d W.2.2
  choose U hU hUd using hex
  let G : {W : Submodule F (Fin n → F) // finrank F W = d + r ∧
      d ≤ finrank F (LW F T W)} → SubT T d (d + r) :=
    fun W => ⟨(U W, W.1), hUd W, W.2.1, (subrep_iff T _ _).mpr (hU W)⟩
  have hG : Function.Injective G := by
    intro a b hab
    simp only [G, Subtype.mk.injEq, Prod.mk.injEq] at hab
    exact Subtype.ext hab.2
  exact Nat.card_le_card_of_injective G hG

lemma Cq_ge (q : ℝ) (hq : 2 ≤ q) : q / (q - 1) ≤ Cq q := by
  have hfac : ∀ i : ℕ, (1 - q ^ (-((i : ℤ) + 1)))⁻¹ ≤ Real.exp (2 * (1 / 2) ^ (i + 1)) := by
    intro i
    have hx : q ^ (-((i : ℤ) + 1)) = ((q ^ (i + 1))⁻¹) := by
      rw [zpow_neg]; norm_cast
    rw [hx]
    have h2 : (2 : ℝ) ^ (i + 1) ≤ q ^ (i + 1) := pow_le_pow_left₀ (by norm_num) hq _
    have hxle : (q ^ (i + 1))⁻¹ ≤ (1 / 2) ^ (i + 1) := by
      rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) h2
    have hxpos : 0 < (q ^ (i + 1))⁻¹ := by positivity
    have hhalf : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    set x := (q ^ (i + 1))⁻¹
    calc (1 - x)⁻¹ ≤ 1 + 2 * x := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      _ ≤ 1 + 2 * (1 / 2) ^ (i + 1) := by linarith
      _ ≤ Real.exp (2 * (1 / 2) ^ (i + 1)) := by
          have := Real.add_one_le_exp (2 * (1 / 2 : ℝ) ^ (i + 1)); linarith
  have hfpos : ∀ i : ℕ, 0 ≤ (1 - q ^ (-((i : ℤ) + 1)))⁻¹ := by
    intro i
    have hx : q ^ (-((i : ℤ) + 1)) = ((q ^ (i + 1))⁻¹) := by
      rw [zpow_neg]; norm_cast
    rw [hx]
    have : (q ^ (i + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have h1 : (q ^ (i + 1))⁻¹ < 1 := by
      apply inv_lt_one_of_one_lt₀
      exact one_lt_pow₀ (by linarith) (by omega)
    exact inv_nonneg.mpr (by linarith)
  have hbdd : BddAbove (Set.range fun N : ℕ => ∏ i ∈ Finset.range N, (1 - q ^ (-((i : ℤ) + 1)))⁻¹) := by
    refine ⟨Real.exp 2, ?_⟩
    rintro _ ⟨N, rfl⟩
    calc ∏ i ∈ Finset.range N, (1 - q ^ (-((i : ℤ) + 1)))⁻¹
        ≤ ∏ i ∈ Finset.range N, Real.exp (2 * (1 / 2) ^ (i + 1)) :=
          Finset.prod_le_prod (fun i _ => hfpos i) (fun i _ => hfac i)
      _ = Real.exp (∑ i ∈ Finset.range N, 2 * (1 / 2) ^ (i + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          have := sum_geometric_two_le N
          have e : ∑ i ∈ Finset.range N, 2 * (1 / 2 : ℝ) ^ (i + 1) =
              ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i := by
            apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring
          rw [e]; linarith
  have := le_ciSup hbdd 1
  simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, zero_add] at this
  unfold Cq
  refine le_trans (le_of_eq ?_) this
  rw [zpow_neg, zpow_one]
  have : q - 1 ≠ 0 := by linarith
  field_simp

end JR8

theorem solution (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (T : Fin 2 → Matrix (Fin n) (Fin n) F) (d r : ℕ) :
    (numWitnesses F T d r : ℝ) ≤ numSubreps F T d (d + r) ∧
      (numSubreps F T d (d + r) : ℝ) - numWitnesses F T d r ≤
        Cq (Fintype.card F) * (Fintype.card F : ℝ) ^ d * numSubreps F T (d + 1) (d + r) := by
  refine ⟨by exact_mod_cast JR8.part0 T d r, ?_⟩
  have h1 := JR8.part1 T d r
  have h2 := JR8.part2 T d r
  set D := Nat.card {a : JR8.SubT T d (d + r) // a.1.1 ≠ LW F T a.1.2}
  set S := numSubreps F T d (d + r)
  set S1 := numSubreps F T (d + 1) (d + r)
  set X := numWitnesses F T d r
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hC := JR8.Cq_ge (q : ℝ) hqR
  have h1R : (S : ℝ) ≤ X + D := by exact_mod_cast h1
  have hqpow : 1 ≤ q ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have h2R : (D : ℝ) * ((q : ℝ) - 1) ≤ S1 * ((q : ℝ) ^ (d + 1) - 1) := by
    have := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub hqpow] at this
    exact this
  have hS1 : (0 : ℝ) ≤ S1 := Nat.cast_nonneg _
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hD : (D : ℝ) ≤ S1 * ((q : ℝ) / ((q : ℝ) - 1)) * (q : ℝ) ^ d := by
    rw [← mul_le_mul_iff_of_pos_right hq1]
    calc (D : ℝ) * ((q : ℝ) - 1) ≤ S1 * ((q : ℝ) ^ (d + 1) - 1) := h2R
      _ ≤ S1 * (q : ℝ) ^ (d + 1) := by nlinarith
      _ = S1 * ((q : ℝ) / ((q : ℝ) - 1)) * (q : ℝ) ^ d * ((q : ℝ) - 1) := by
          field_simp; ring
  have hqd : (0 : ℝ) ≤ (q : ℝ) ^ d := by positivity
  calc (S : ℝ) - X ≤ D := by linarith
    _ ≤ S1 * ((q : ℝ) / ((q : ℝ) - 1)) * (q : ℝ) ^ d := hD
    _ ≤ S1 * Cq q * (q : ℝ) ^ d := by
        apply mul_le_mul_of_nonneg_right _ hqd
        exact mul_le_mul_of_nonneg_left hC hS1
    _ = Cq q * (q : ℝ) ^ d * S1 := by ring
