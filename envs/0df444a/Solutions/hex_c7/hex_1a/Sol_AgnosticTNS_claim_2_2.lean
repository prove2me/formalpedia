-- Prove2me | solution 1 for AgnosticTNS.claim_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:11:45.357691+00:00
-- url     : https://prove2.me/submissions/ea5eefc3-a6d9-488a-8768-80d5df2379b2

import Mathlib
import Definitions.hex_02.hex_c6.Def_AgnosticTNS_TNS
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.Aux.CUT
open AgnosticTNS
open Classical

variable {n d : ℕ}

def glue (S : Finset (Fin n)) (a : ↥S → Fin d) (z : {i // i ∉ S} → Fin d) : Fin n → Fin d :=
  fun i => if h : i ∈ S then a ⟨i, h⟩ else z ⟨i, h⟩

def Mmat (S : Finset (Fin n)) (ψ : (Fin n → Fin d) → ℂ) :
    Matrix (↥S → Fin d) ({i // i ∉ S} → Fin d) ℂ :=
  Matrix.of fun a z => ψ (glue S a z)

lemma glue_iff (S : Finset (Fin n)) (a b : ↥S → Fin d) (z : {i // i ∉ S} → Fin d)
    (x y : Fin n → Fin d) :
    (x = glue S a z ∧ y = glue S b z) ↔ ((fun i => x i.1) = z ∧
      ((∀ i : ↥S, x i = a i) ∧ (∀ i : ↥S, y i = b i) ∧ (∀ i, i ∉ S → x i = y i))) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i; simp [glue, i.2]
    · intro i; simp [glue, i.2]
    · intro i; simp [glue, i.2]
    · intro i hi; simp [glue, hi]
  · rintro ⟨rfl, h1, h2, h3⟩
    constructor
    · funext i
      by_cases hi : i ∈ S
      · have := h1 ⟨i, hi⟩; simp only at this; simp [glue, hi, this]
      · simp [glue, hi]
    · funext i
      by_cases hi : i ∈ S
      · have := h2 ⟨i, hi⟩; simp only at this; simp [glue, hi, this]
      · simp [glue, hi, h3 i hi]

lemma ptrace_eq (S : Finset (Fin n)) (ψ : (Fin n → Fin d) → ℂ) :
    ptrace S (vecMulVec ψ (star ψ)) = Mmat S ψ * (Mmat S ψ)ᴴ := by
  ext a b
  simp only [ptrace, Mmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    vecMulVec_apply, Pi.star_apply]
  have h1 : ∀ z, ψ (glue S a z) * star (ψ (glue S b z)) =
      ∑ x, ∑ y, if (x = glue S a z ∧ y = glue S b z) then ψ x * star (ψ y) else 0 := by
    intro z
    simp [ite_and, Finset.sum_ite_eq']
  simp_rw [h1]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [glue_iff, ite_and]
  rw [Finset.sum_ite_eq]
  simp

variable (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ)
  (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ) (S : Finset (Fin n))

def U (a : ↥S → Fin d) (j : (e : G.edgeSet) → Fin (w e)) : ℂ :=
  ∏ v : ↥S, φ v.1 (a v) (fun e => j ⟨e.1, G.incidenceSet_subset v.1 e.2⟩)

def V (z : {i // i ∉ S} → Fin d) (j : (e : G.edgeSet) → Fin (w e)) : ℂ :=
  ∏ v : {i // i ∉ S}, φ v.1 (z v) (fun e => j ⟨e.1, G.incidenceSet_subset v.1 e.2⟩)

lemma tn_eq (a : ↥S → Fin d) (z : {i // i ∉ S} → Fin d) :
    tnState G w φ (glue S a z) = ∑ j, U G w φ S a j * V G w φ S z j := by
  unfold tnState U V
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun i => i ∈ S)]
  congr 1
  · exact Finset.prod_congr (by convert rfl) (fun v _ => by simp [glue, v.2])
  · exact Finset.prod_congr (by convert rfl) (fun v _ => by simp [glue, v.2])

def Oside (e : G.edgeSet) : Prop := ∀ u, u ∈ (e : Sym2 (Fin n)) → u ∉ S

lemma not_oside_of_cut (e : G.edgeSet) (he : e ∈ cut G S) : ¬ Oside G S e := by
  unfold cut at he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨u, hu, v, hv, he⟩ := he
  intro h
  exact h u (by rw [he]; exact Sym2.mem_mk_left u v) hu

lemma U_congr (a : ↥S → Fin d) (j j' : (e : G.edgeSet) → Fin (w e))
    (h : ∀ e, ¬ Oside G S e → j e = j' e) : U G w φ S a j = U G w φ S a j' := by
  unfold U
  refine Finset.prod_congr rfl fun v _ => ?_
  refine congrArg (φ v.1 (a v)) (funext fun e => h _ ?_)
  intro ho
  exact ho v.1 e.2.2 v.2

lemma V_congr (z : {i // i ∉ S} → Fin d) (j j' : (e : G.edgeSet) → Fin (w e))
    (h : ∀ e, (Oside G S e ∨ e ∈ cut G S) → j e = j' e) : V G w φ S z j = V G w φ S z j' := by
  unfold V
  refine Finset.prod_congr rfl fun v _ => ?_
  refine congrArg (φ v.1 (z v)) (funext fun e => h _ ?_)
  by_cases ho : Oside G S ⟨e.1, G.incidenceSet_subset v.1 e.2⟩
  · exact Or.inl ho
  · right
    unfold Oside at ho
    push Not at ho
    obtain ⟨u, hue, huS⟩ := ho
    have hne : u ≠ v.1 := fun h => v.2 (h ▸ huS)
    unfold cut
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, huS, v.1, v.2, ((Sym2.mem_and_mem_iff hne).1 ⟨hue, e.2.2⟩)⟩

def rC (j : (e : G.edgeSet) → Fin (w e)) : (e : ↥(cut G S)) → Fin (w e.1) := fun e => j e.1

noncomputable def Ma (α : (e : ↥(cut G S)) → Fin (w e.1)) :
    (↥S → Fin d) → ({i // i ∉ S} → Fin d) → ℂ :=
  fun a z => ∑ j, if rC G w S j = α then U G w φ S a j * V G w φ S z j else 0

noncomputable def sw (p : ((e : G.edgeSet) → Fin (w e)) × ((e : G.edgeSet) → Fin (w e))) :
    ((e : G.edgeSet) → Fin (w e)) × ((e : G.edgeSet) → Fin (w e)) :=
  (fun e => if Oside G S e then p.2 e else p.1 e, fun e => if Oside G S e then p.1 e else p.2 e)

lemma sw_invol : Function.Involutive (sw G w S) := by
  intro p
  ext e <;> simp only [sw] <;> split_ifs <;> rfl

lemma Ma_minor (α : (e : ↥(cut G S)) → Fin (w e.1)) (a a' : ↥S → Fin d)
    (z z' : {i // i ∉ S} → Fin d) :
    Ma G w φ S α a z * Ma G w φ S α a' z' = Ma G w φ S α a z' * Ma G w φ S α a' z := by
  unfold Ma
  simp only [Finset.sum_mul_sum, ite_zero_mul_ite_zero]
  rw [← Finset.sum_product', ← Finset.sum_product']
  simp only [Finset.univ_product_univ]
  let T : (((e : G.edgeSet) → Fin (w e)) × ((e : G.edgeSet) → Fin (w e))) → ℂ := fun p =>
    if rC G w S p.1 = α ∧ rC G w S p.2 = α then
      U G w φ S a p.1 * V G w φ S z' p.1 * (U G w φ S a' p.2 * V G w φ S z p.2) else 0
  have key : ∀ p, (if rC G w S p.1 = α ∧ rC G w S p.2 = α then
      U G w φ S a p.1 * V G w φ S z p.1 * (U G w φ S a' p.2 * V G w φ S z' p.2) else 0) =
      T (sw G w S p) := by
    intro p
    have r1 : rC G w S (sw G w S p).1 = rC G w S p.1 := by
      funext e; simp [rC, sw, not_oside_of_cut G S e.1 e.2]
    have r2 : rC G w S (sw G w S p).2 = rC G w S p.2 := by
      funext e; simp [rC, sw, not_oside_of_cut G S e.1 e.2]
    simp only [T, r1, r2]
    split_ifs with hc
    · obtain ⟨h1, h2⟩ := hc
      have agree : ∀ e, e ∈ cut G S → p.1 e = p.2 e := by
        intro e he
        have := congrFun h1 ⟨e, he⟩; have := congrFun h2 ⟨e, he⟩
        simp only [rC] at *; simp_all
      rw [U_congr G w φ S a (sw G w S p).1 p.1 (fun e he => by simp [sw, he]),
        U_congr G w φ S a' (sw G w S p).2 p.2 (fun e he => by simp [sw, he]),
        V_congr G w φ S z' (sw G w S p).1 p.2 (fun e he => by
          rcases he with ho | hc
          · simp [sw, ho]
          · simp [sw, not_oside_of_cut G S e hc, agree e hc]),
        V_congr G w φ S z (sw G w S p).2 p.1 (fun e he => by
          rcases he with ho | hc
          · simp [sw, ho]
          · simp [sw, not_oside_of_cut G S e hc, agree e hc])]
      ring
    · rfl
  rw [Finset.sum_congr rfl (fun p _ => key p)]
  exact Equiv.sum_comp (Function.Involutive.toPerm _ (sw_invol G w S)) T

lemma rank_one_factor {A Z : Type} (N : A → Z → ℂ)
    (h : ∀ a a' z z', N a z * N a' z' = N a z' * N a' z) :
    ∃ u : A → ℂ, ∃ v : Z → ℂ, ∀ a z, N a z = u a * v z := by
  by_cases h0 : ∃ a0 z0, N a0 z0 ≠ 0
  · obtain ⟨a0, z0, hne⟩ := h0
    refine ⟨fun a => N a z0, fun z => N a0 z / N a0 z0, fun a z => ?_⟩
    rw [mul_div_assoc', eq_div_iff hne]
    exact h a a0 z z0
  · push Not at h0
    exact ⟨0, 0, fun a z => by simp [h0 a z]⟩

lemma main_bound :
    (ptrace S (vecMulVec (tnState G w φ) (star (tnState G w φ)))).rank ≤
      ∏ e ∈ cut G S, w e := by
  rw [ptrace_eq]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  have hfac : ∀ α, ∃ u : (↥S → Fin d) → ℂ, ∃ v : ({i // i ∉ S} → Fin d) → ℂ,
      ∀ a z, Ma G w φ S α a z = u a * v z :=
    fun α => rank_one_factor _ (Ma_minor G w φ S α)
  choose u v huv using hfac
  have hM : Mmat S (tnState G w φ) =
      (Matrix.of fun a α => u α a) * (Matrix.of fun α z => v α z) := by
    ext a z
    simp only [Mmat, Matrix.of_apply, Matrix.mul_apply, ← huv, Ma]
    rw [tn_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [hM]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  have hw := Matrix.rank_le_card_width (Matrix.of fun (a : ↥S → Fin d) (α : (e : ↥(cut G S)) → Fin (w e.1)) => u α a)
  refine hw.trans ?_
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Finset.prod_coe_sort (cut G S) w).le

end AgnosticTNS.Aux.CUT

open AgnosticTNS

theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (G : SimpleGraph (Fin n))
    (w : G.edgeSet → ℕ) (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNS d G w) (S : Finset (Fin n)) :
    (ptrace S (vecMulVec ψ (star ψ))).rank ≤ ∏ e ∈ cut G S, w e ∧
      ∀ χ : ℕ, (∀ e, w e ≤ χ) → (ptrace S (vecMulVec ψ (star ψ))).rank ≤ χ ^ (cut G S).card := by
  simp only [TNS, Set.mem_ofPred_eq] at hψ
  obtain ⟨⟨φ, rfl⟩, -⟩ := hψ
  have h1 := AgnosticTNS.Aux.CUT.main_bound G w φ S
  exact ⟨h1, fun χ hχ => h1.trans (Finset.prod_le_pow_card _ _ _ (fun e _ => hχ e))⟩
