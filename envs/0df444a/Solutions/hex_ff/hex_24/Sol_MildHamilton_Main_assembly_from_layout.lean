-- Prove2me | solution 1 for MildHamilton.Main.assembly_from_layout
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:27:00.288812+00:00
-- url     : https://prove2.me/submissions/e84b4c99-9038-41c7-900e-742ca0a2dc72

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router
import Theorems.hex_3f.hex_63.Thm_MildHamilton_Main_router_lemma
import Theorems.hex_83.hex_7b.Thm_MildHamilton_Main_long_path_cutdense
import Theorems.hex_49.hex_c8.Thm_MildHamilton_Main_router_extend
import Theorems.hex_95.hex_ae.Thm_MildHamilton_Main_leftover_partition
import Theorems.hex_1e.hex_ea.Thm_MildHamilton_Main_layer_matching
import Theorems.hex_24.hex_38.Thm_MildHamilton_Main_chain_hamiltonian
open MildHamilton.Main
namespace MHx_AS
variable {V : Type*}
lemma nbr_union_le (G : SimpleGraph V) [DecidableEq V] (v : V) (X Y : Finset V) :
    nbrCount G v (X ∪ Y) ≤ nbrCount G v X + nbrCount G v Y := by
  classical
  unfold nbrCount
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _
lemma nbr_mono (G : SimpleGraph V) (v : V) {X Y : Finset V} (h : X ⊆ Y) :
    nbrCount G v X ≤ nbrCount G v Y := by
  classical
  unfold nbrCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)
lemma nbr_union_disj (G : SimpleGraph V) [DecidableEq V] (v : V) (X Y : Finset V)
    (h : Disjoint X Y) : nbrCount G v (X ∪ Y) = nbrCount G v X + nbrCount G v Y := by
  classical
  unfold nbrCount
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)
lemma nbr_insert_le (G : SimpleGraph V) [DecidableEq V] (v a : V) (X : Finset V) :
    nbrCount G v (insert a X) ≤ nbrCount G v X + 1 := by
  classical
  calc nbrCount G v (insert a X) = nbrCount G v ({a} ∪ X) := by rw [Finset.insert_eq]
    _ ≤ nbrCount G v {a} + nbrCount G v X := nbr_union_le G v _ _
    _ ≤ 1 + nbrCount G v X := by
        gcongr
        unfold nbrCount
        exact (Finset.card_filter_le _ _).trans (by simp)
    _ = nbrCount G v X + 1 := by ring
lemma nbr_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hreg : G.IsRegularOfDegree d) (v : V) : nbrCount G v Finset.univ = d := by
  classical
  rw [← hreg v, ← SimpleGraph.card_neighborFinset_eq_degree]
  unfold nbrCount
  congr 1
  ext x
  simp
lemma nbr_pos_exists (G : SimpleGraph V) (v : V) (X : Finset V) (h : 0 < nbrCount G v X) :
    ∃ x ∈ X, G.Adj v x := by
  classical
  unfold nbrCount at h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  rw [Finset.mem_filter] at hx
  exact ⟨x, hx.1, hx.2⟩
lemma transport (G : SimpleGraph V) {S S' U U' : Finset V} (h1 : S = U) (h2 : S' = U')
    (H : ∃ g : ↥U → ↥U', Function.Bijective g ∧ ∀ x : ↥U, G.Adj (x : V) (g x : V)) :
    ∃ f : ↥S → ↥S', Function.Bijective f ∧ ∀ x : ↥S, G.Adj (x : V) (f x : V) := by
  subst h1; subst h2; exact H
lemma lower_of_abs {x D η : ℝ} (h : |x - D| ≤ η * D) : (1 - η) * D ≤ x := by
  have := (abs_le.mp h).1; linarith
lemma upper_of_abs {x D η : ℝ} (h : |x - D| ≤ η * D) : x ≤ (1 + η) * D := by
  have := (abs_le.mp h).2; linarith
lemma arith_P (n d m h t δ w dP : ℝ) (hn : 0 < n) (hd : 0 ≤ d) (hm : 0 < m) (hh : 0 ≤ h)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hw : 0 ≤ w) (ht : 0 ≤ t) (htk : n - w ≤ t * (m + h))
    (hE : δ / 10000 + w / n + h / (m + h) ≤ δ / 3100)
    (hdP : dP ≤ d - (1 - δ / 10000) * (t + 2) * (m / n * d)) :
    7 * dP ≤ δ * (m / n * d) / 200 * t := by
  have hmh : 0 < m + h := by linarith
  set E := w / n with hEdef
  set H := h / (m + h) with hHdef
  have hE0 : 0 ≤ E := div_nonneg hw hn.le
  have hH0 : 0 ≤ H := div_nonneg hh hmh.le
  have hEH : E + H ≤ δ / 3100 := by linarith
  have h1E : 1 - E ≤ t * (m + h) / n := by
    rw [le_div_iff₀ hn]; rw [hEdef]; field_simp; linarith
  have h1H : 1 - H = m / (m + h) := by rw [hHdef]; field_simp; ring
  have htm : t * m / n = (t * (m + h) / n) * (m / (m + h)) := by field_simp
  have hg : 1 - E - H ≤ t * m / n := by
    rw [htm, ← h1H]
    have h1 : 0 ≤ 1 - E := by linarith
    have h2 : 0 ≤ 1 - H := by linarith
    calc 1 - E - H ≤ (1 - E) * (1 - H) := by nlinarith
      _ ≤ (t * (m + h) / n) * (1 - H) := mul_le_mul_of_nonneg_right h1E h2
  have hg' : 1 - E - H ≤ (t + 2) * (m / n) := by
    have : t * m / n ≤ (t + 2) * (m / n) := by
      rw [mul_div_assoc]; apply mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hm.le hn.le)
    linarith
  have hε : 0 ≤ 1 - δ / 10000 := by linarith
  have hdP' : dP ≤ (δ / 3100) * d := by
    have : (1 - δ / 10000) * (1 - E - H) * d ≤ (1 - δ / 10000) * (t + 2) * (m / n * d) := by
      have := mul_le_mul_of_nonneg_left hg' hε
      have := mul_le_mul_of_nonneg_right this hd
      nlinarith
    have h2 : d - (1 - δ / 10000) * (1 - E - H) * d ≤ (δ / 3100) * d := by
      have : (1 - (1 - δ / 10000) * (1 - E - H)) ≤ δ / 3100 := by nlinarith
      nlinarith
    linarith
  have hR : δ * d * (1 - E - H) / 200 ≤ δ * (m / n * d) / 200 * t := by
    have : (1 - E - H) ≤ t * m / n := hg
    have e : δ * (m / n * d) / 200 * t = δ * d * (t * m / n) / 200 := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hδ.le hd)
    linarith
  have hd0 : 0 ≤ δ * d := mul_nonneg hδ.le hd
  have : 7 * (δ / 3100 * d) ≤ δ * d * (1 - E - H) / 200 := by
    have : 1 - E - H ≥ 1 - 1 / 6200 := by linarith
    nlinarith
  linarith
end MHx_AS
open MildHamilton.Main
namespace MHx_AS
variable {V : Type} [DecidableEq V]
def core (L : Layout V) : Finset V :=
  L.RC ∪ L.RU ∪ L.RV ∪ L.Q1 ∪ L.Q2 ∪ L.A0 ∪ L.A1 ∪ L.B0 ∪ L.B1
lemma sub_core1 (L : Layout V) : L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1) ∪ L.RC ∪ L.RU ∪ L.RV ⊆ core L := by
  intro y hy
  simp only [Finset.mem_union] at hy
  simp only [core, Finset.mem_union]
  rcases hy with (((((h1 | h1) | (h1 | h1)) | h1) | h1) | h1) <;> simp [h1]
lemma sub_core2 (L : Layout V) : L.Q1 ∪ L.Q2 ⊆ core L := by
  intro y hy
  simp only [Finset.mem_union] at hy
  simp only [core, Finset.mem_union]
  rcases hy with h1 | h1 <;> simp [h1]
lemma blockC (L : Layout V) (i : ℕ) (hi : 1 ≤ i) : L.block (i + 8) = L.C i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [show j + 1 + 8 = j + 9 by omega]
  rfl
lemma C_disj_core (L : Layout V) {T : ℕ}
    (hdis : ∀ i j, i < T + 9 → j < T + 9 → i ≠ j → Disjoint (L.block i) (L.block j))
    (i : ℕ) (hi : 1 ≤ i) (hiT : i ≤ T) : Disjoint (L.C i) (core L) := by
  have h := fun j (hj : j < 9) => hdis (i + 8) j (by omega) (by omega) (by omega)
  simp only [blockC L i hi] at h
  simp only [core, Finset.disjoint_union_right]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
    h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩, h 7 (by omega)⟩, h 8 (by omega)⟩
lemma C_disj (L : Layout V) {T : ℕ}
    (hdis : ∀ i j, i < T + 9 → j < T + 9 → i ≠ j → Disjoint (L.block i) (L.block j))
    (i j : ℕ) (hi : 1 ≤ i) (hiT : i ≤ T) (hj : 1 ≤ j) (hjT : j ≤ T) (hij : i ≠ j) :
    Disjoint (L.C i) (L.C j) := by
  have := hdis (i + 8) (j + 8) (by omega) (by omega) (by omega)
  rwa [blockC L i hi, blockC L j hj] at this
lemma bip_nbr_le (G : SimpleGraph V) (X Y : Finset V) (hXY : Disjoint X Y) (v : V) (hv : v ∈ X) :
    nbrCount (bipGraph G X Y) v (X ∪ Y) ≤ nbrCount G v Y := by
  classical
  unfold nbrCount
  apply Finset.card_le_card
  intro y hy
  rw [Finset.mem_filter] at hy ⊢
  have hy2 : G.Adj v y ∧ ((v ∈ X ∧ y ∈ Y) ∨ (v ∈ Y ∧ y ∈ X)) := hy.2
  rcases hy2.2 with ⟨_, h⟩ | ⟨h, _⟩
  · exact ⟨h, hy2.1⟩
  · exact absurd h (Finset.disjoint_left.mp hXY hv)
lemma bip_nbr_le' (G : SimpleGraph V) (X Y : Finset V) (hXY : Disjoint X Y) (v : V) (hv : v ∈ Y) :
    nbrCount (bipGraph G X Y) v (X ∪ Y) ≤ nbrCount G v X := by
  classical
  unfold nbrCount
  apply Finset.card_le_card
  intro y hy
  rw [Finset.mem_filter] at hy ⊢
  have hy2 : G.Adj v y ∧ ((v ∈ X ∧ y ∈ Y) ∨ (v ∈ Y ∧ y ∈ X)) := hy.2
  rcases hy2.2 with ⟨h, _⟩ | ⟨_, h⟩
  · exact absurd hv (Finset.disjoint_left.mp hXY h)
  · exact ⟨h, hy2.1⟩
lemma half_le (G : SimpleGraph V) (L0 R0 : Finset V) (D δ : ℝ)
    (hg : GoodPair G L0 R0 D δ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hD : 0 ≤ D) (v : V) :
    D / 2 ≤ (nbrCount G v L0 : ℝ) ∧ D / 2 ≤ (nbrCount G v R0 : ℝ) := by
  have h1 := lower_of_abs (hg.2.2.2 v).1
  have h2 := lower_of_abs (hg.2.2.2 v).2
  constructor <;> nlinarith
lemma lm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L0 R0 X Y : Finset V) (D δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hD : 0 < D) (hL : 1 ≤ L0.card)
    (hgood : GoodPair G L0 R0 D δ)
    (hLX : Disjoint L0 X) (hLY : Disjoint L0 Y) (hRX : Disjoint R0 X) (hRY : Disjoint R0 Y)
    (hXY : Disjoint X Y) (hXYc : X.card = Y.card)
    (hR0X : ∀ v, (nbrCount G v X : ℝ) ≤ δ * D / 100)
    (hL0Y : ∀ v, (nbrCount G v Y : ℝ) ≤ δ * D / 100) :
    ∃ f : ↥(L0 ∪ X) → ↥(R0 ∪ Y), Function.Bijective f ∧ ∀ x : ↥(L0 ∪ X), G.Adj (x : V) (f x : V) :=
  layer_matching G L0 R0 X Y D δ hδ hδ1 hD hL hgood hLX hLY hRX hRY hXY hXYc
    (fun x _ => (half_le G L0 R0 D δ hgood hδ hδ1 hD.le x).2)
    (fun y _ => (half_le G L0 R0 D δ hgood hδ hδ1 hD.le y).1)
    (fun v _ => hR0X v) (fun v _ => hL0Y v)
lemma router_step [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout V} {d : ℕ}
    {δ : ℝ} {s mR mQ m h T : ℕ} (c : ℝ)
    (H : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (RC RU RV A B : Finset V) (k : ℕ) (DU DC δ : ℝ),
      0 < δ → δ ≤ 1 / 2 → 2 ≤ k → A.card = k → B.card = k →
      Disjoint A B → Disjoint (A ∪ B) (RC ∪ RU ∪ RV) → Disjoint RC (RU ∪ RV) →
      GoodPair G RU RV DU δ → 0 < DU → 2 ≤ RU.card →
      134 ≤ DC → (∀ x ∈ RC, 3 / 4 * DC ≤ (nbrCount G x RC : ℝ) ∧ (nbrCount G x RC : ℝ) ≤ 5 / 4 * DC) →
      (k : ℝ) ≤ RC.card / (100 * Real.log RC.card) →
      4 * RU.card ≤ Fintype.card V →
      (∀ v ∈ RU ∪ RV, (nbrCount G v (A ∪ B ∪ RC) : ℝ) * Real.log (Fintype.card V) ≤ c * δ ^ 2 * DU) →
      ∃ W : Finset V, W ⊆ A ∪ B ∪ RC ∪ RU ∪ RV ∧ IsHamiltonRouter G.Adj W A B)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hL : L.IsGood G d δ s mR mQ m h T)
    (hm : 2 ≤ m) (hT : 1 ≤ T) (hmR : 2 ≤ mR) (hd : 0 < d) (hn : 0 < Fintype.card V)
    (hks : ((m + h : ℕ) : ℝ) ≤ s / (100 * Real.log s))
    (hDC : 134 ≤ (s : ℝ) / Fintype.card V * d)
    (h4 : 4 * mR ≤ Fintype.card V)
    (hlog : (3 * ((m : ℝ) / Fintype.card V * d) + 2 * ((s : ℝ) / Fintype.card V * d)) *
          Real.log (Fintype.card V) ≤ c * δ ^ 2 * ((mR : ℝ) / Fintype.card V * d)) :
    ∃ W : Finset V, W ⊆ L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1) ∪ L.RC ∪ L.RU ∪ L.RV ∧
      IsHamiltonRouter G.Adj W (L.A0 ∪ L.A1) (L.B0 ∪ L.B1) := by
  have hdis := hL.disjoint
  have dj : ∀ i j, i < 9 → j < 9 → i ≠ j → Disjoint (L.block i) (L.block j) :=
    fun i j hi hj hij => hdis i j (by omega) (by omega) hij
  have hcA : (L.A0 ∪ L.A1).card = m + h := by
    have e : Disjoint L.A0 L.A1 := dj 5 6 (by omega) (by omega) (by omega)
    rw [Finset.card_union_of_disjoint e, hL.card_A0, hL.card_A1]
  have hcB : (L.B0 ∪ L.B1).card = m + h := by
    have e : Disjoint L.B0 L.B1 := dj 7 8 (by omega) (by omega) (by omega)
    rw [Finset.card_union_of_disjoint e, hL.card_B0, hL.card_B1]
  have hAB : Disjoint (L.A0 ∪ L.A1) (L.B0 ∪ L.B1) := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    and_intros
    all_goals first | exact dj 0 1 (by decide) (by decide) (by decide) | exact dj 0 2 (by decide) (by decide) (by decide) | exact dj 0 3 (by decide) (by decide) (by decide) | exact dj 0 4 (by decide) (by decide) (by decide) | exact dj 0 5 (by decide) (by decide) (by decide) | exact dj 0 6 (by decide) (by decide) (by decide) | exact dj 0 7 (by decide) (by decide) (by decide) | exact dj 0 8 (by decide) (by decide) (by decide) | exact dj 1 0 (by decide) (by decide) (by decide) | exact dj 1 2 (by decide) (by decide) (by decide) | exact dj 1 3 (by decide) (by decide) (by decide) | exact dj 1 4 (by decide) (by decide) (by decide) | exact dj 1 5 (by decide) (by decide) (by decide) | exact dj 1 6 (by decide) (by decide) (by decide) | exact dj 1 7 (by decide) (by decide) (by decide) | exact dj 1 8 (by decide) (by decide) (by decide) | exact dj 2 0 (by decide) (by decide) (by decide) | exact dj 2 1 (by decide) (by decide) (by decide) | exact dj 2 3 (by decide) (by decide) (by decide) | exact dj 2 4 (by decide) (by decide) (by decide) | exact dj 2 5 (by decide) (by decide) (by decide) | exact dj 2 6 (by decide) (by decide) (by decide) | exact dj 2 7 (by decide) (by decide) (by decide) | exact dj 2 8 (by decide) (by decide) (by decide) | exact dj 3 0 (by decide) (by decide) (by decide) | exact dj 3 1 (by decide) (by decide) (by decide) | exact dj 3 2 (by decide) (by decide) (by decide) | exact dj 3 4 (by decide) (by decide) (by decide) | exact dj 3 5 (by decide) (by decide) (by decide) | exact dj 3 6 (by decide) (by decide) (by decide) | exact dj 3 7 (by decide) (by decide) (by decide) | exact dj 3 8 (by decide) (by decide) (by decide) | exact dj 4 0 (by decide) (by decide) (by decide) | exact dj 4 1 (by decide) (by decide) (by decide) | exact dj 4 2 (by decide) (by decide) (by decide) | exact dj 4 3 (by decide) (by decide) (by decide) | exact dj 4 5 (by decide) (by decide) (by decide) | exact dj 4 6 (by decide) (by decide) (by decide) | exact dj 4 7 (by decide) (by decide) (by decide) | exact dj 4 8 (by decide) (by decide) (by decide) | exact dj 5 0 (by decide) (by decide) (by decide) | exact dj 5 1 (by decide) (by decide) (by decide) | exact dj 5 2 (by decide) (by decide) (by decide) | exact dj 5 3 (by decide) (by decide) (by decide) | exact dj 5 4 (by decide) (by decide) (by decide) | exact dj 5 6 (by decide) (by decide) (by decide) | exact dj 5 7 (by decide) (by decide) (by decide) | exact dj 5 8 (by decide) (by decide) (by decide) | exact dj 6 0 (by decide) (by decide) (by decide) | exact dj 6 1 (by decide) (by decide) (by decide) | exact dj 6 2 (by decide) (by decide) (by decide) | exact dj 6 3 (by decide) (by decide) (by decide) | exact dj 6 4 (by decide) (by decide) (by decide) | exact dj 6 5 (by decide) (by decide) (by decide) | exact dj 6 7 (by decide) (by decide) (by decide) | exact dj 6 8 (by decide) (by decide) (by decide) | exact dj 7 0 (by decide) (by decide) (by decide) | exact dj 7 1 (by decide) (by decide) (by decide) | exact dj 7 2 (by decide) (by decide) (by decide) | exact dj 7 3 (by decide) (by decide) (by decide) | exact dj 7 4 (by decide) (by decide) (by decide) | exact dj 7 5 (by decide) (by decide) (by decide) | exact dj 7 6 (by decide) (by decide) (by decide) | exact dj 7 8 (by decide) (by decide) (by decide) | exact dj 8 0 (by decide) (by decide) (by decide) | exact dj 8 1 (by decide) (by decide) (by decide) | exact dj 8 2 (by decide) (by decide) (by decide) | exact dj 8 3 (by decide) (by decide) (by decide) | exact dj 8 4 (by decide) (by decide) (by decide) | exact dj 8 5 (by decide) (by decide) (by decide) | exact dj 8 6 (by decide) (by decide) (by decide) | exact dj 8 7 (by decide) (by decide) (by decide)
  have hABR : Disjoint (L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1)) (L.RC ∪ L.RU ∪ L.RV) := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    and_intros
    all_goals first | exact dj 0 1 (by decide) (by decide) (by decide) | exact dj 0 2 (by decide) (by decide) (by decide) | exact dj 0 3 (by decide) (by decide) (by decide) | exact dj 0 4 (by decide) (by decide) (by decide) | exact dj 0 5 (by decide) (by decide) (by decide) | exact dj 0 6 (by decide) (by decide) (by decide) | exact dj 0 7 (by decide) (by decide) (by decide) | exact dj 0 8 (by decide) (by decide) (by decide) | exact dj 1 0 (by decide) (by decide) (by decide) | exact dj 1 2 (by decide) (by decide) (by decide) | exact dj 1 3 (by decide) (by decide) (by decide) | exact dj 1 4 (by decide) (by decide) (by decide) | exact dj 1 5 (by decide) (by decide) (by decide) | exact dj 1 6 (by decide) (by decide) (by decide) | exact dj 1 7 (by decide) (by decide) (by decide) | exact dj 1 8 (by decide) (by decide) (by decide) | exact dj 2 0 (by decide) (by decide) (by decide) | exact dj 2 1 (by decide) (by decide) (by decide) | exact dj 2 3 (by decide) (by decide) (by decide) | exact dj 2 4 (by decide) (by decide) (by decide) | exact dj 2 5 (by decide) (by decide) (by decide) | exact dj 2 6 (by decide) (by decide) (by decide) | exact dj 2 7 (by decide) (by decide) (by decide) | exact dj 2 8 (by decide) (by decide) (by decide) | exact dj 3 0 (by decide) (by decide) (by decide) | exact dj 3 1 (by decide) (by decide) (by decide) | exact dj 3 2 (by decide) (by decide) (by decide) | exact dj 3 4 (by decide) (by decide) (by decide) | exact dj 3 5 (by decide) (by decide) (by decide) | exact dj 3 6 (by decide) (by decide) (by decide) | exact dj 3 7 (by decide) (by decide) (by decide) | exact dj 3 8 (by decide) (by decide) (by decide) | exact dj 4 0 (by decide) (by decide) (by decide) | exact dj 4 1 (by decide) (by decide) (by decide) | exact dj 4 2 (by decide) (by decide) (by decide) | exact dj 4 3 (by decide) (by decide) (by decide) | exact dj 4 5 (by decide) (by decide) (by decide) | exact dj 4 6 (by decide) (by decide) (by decide) | exact dj 4 7 (by decide) (by decide) (by decide) | exact dj 4 8 (by decide) (by decide) (by decide) | exact dj 5 0 (by decide) (by decide) (by decide) | exact dj 5 1 (by decide) (by decide) (by decide) | exact dj 5 2 (by decide) (by decide) (by decide) | exact dj 5 3 (by decide) (by decide) (by decide) | exact dj 5 4 (by decide) (by decide) (by decide) | exact dj 5 6 (by decide) (by decide) (by decide) | exact dj 5 7 (by decide) (by decide) (by decide) | exact dj 5 8 (by decide) (by decide) (by decide) | exact dj 6 0 (by decide) (by decide) (by decide) | exact dj 6 1 (by decide) (by decide) (by decide) | exact dj 6 2 (by decide) (by decide) (by decide) | exact dj 6 3 (by decide) (by decide) (by decide) | exact dj 6 4 (by decide) (by decide) (by decide) | exact dj 6 5 (by decide) (by decide) (by decide) | exact dj 6 7 (by decide) (by decide) (by decide) | exact dj 6 8 (by decide) (by decide) (by decide) | exact dj 7 0 (by decide) (by decide) (by decide) | exact dj 7 1 (by decide) (by decide) (by decide) | exact dj 7 2 (by decide) (by decide) (by decide) | exact dj 7 3 (by decide) (by decide) (by decide) | exact dj 7 4 (by decide) (by decide) (by decide) | exact dj 7 5 (by decide) (by decide) (by decide) | exact dj 7 6 (by decide) (by decide) (by decide) | exact dj 7 8 (by decide) (by decide) (by decide) | exact dj 8 0 (by decide) (by decide) (by decide) | exact dj 8 1 (by decide) (by decide) (by decide) | exact dj 8 2 (by decide) (by decide) (by decide) | exact dj 8 3 (by decide) (by decide) (by decide) | exact dj 8 4 (by decide) (by decide) (by decide) | exact dj 8 5 (by decide) (by decide) (by decide) | exact dj 8 6 (by decide) (by decide) (by decide) | exact dj 8 7 (by decide) (by decide) (by decide)
  have hRC : Disjoint L.RC (L.RU ∪ L.RV) := by
    rw [Finset.disjoint_union_right]
    exact ⟨dj 0 1 (by omega) (by omega) (by omega), dj 0 2 (by omega) (by omega) (by omega)⟩
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmRR : (0 : ℝ) < mR := by exact_mod_cast (by omega : 0 < mR)
  have hDU : (0 : ℝ) < (mR : ℝ) / Fintype.card V * d := mul_pos (div_pos hmRR hnR) hdR
  set D : ℝ := (m : ℝ) / Fintype.card V * d with hD
  set DC : ℝ := (s : ℝ) / Fintype.card V * d with hDCdef
  have hD0 : 0 ≤ D := by positivity
  have hDC0 : 0 ≤ DC := by positivity
  have hlogn : 0 ≤ Real.log (Fintype.card V) := Real.log_nonneg (by exact_mod_cast hn)
  obtain ⟨W, hW, hR⟩ := H V G L.RC L.RU L.RV (L.A0 ∪ L.A1) (L.B0 ∪ L.B1) (m + h)
    ((mR : ℝ) / Fintype.card V * d) DC δ hδ hδ2 (by omega) hcA hcB hAB hABR hRC hL.pair_R hDU
    (by rw [hL.card_RU]; omega) hDC
    (fun x _ => by
      have := abs_le.mp (hL.deg_RC x)
      constructor <;> linarith [this.1, this.2])
    (by rw [hL.card_RC]; exact hks) (by rw [hL.card_RU]; exact h4)
    (fun v _ => by
      have e1 := nbr_union_le G v (L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1)) L.RC
      have e2 := nbr_union_le G v (L.A0 ∪ L.A1) (L.B0 ∪ L.B1)
      have e3 := nbr_union_le G v L.A0 L.A1
      have e4 := nbr_union_le G v L.B0 L.B1
      have hsum : (nbrCount G v (L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1) ∪ L.RC) : ℝ) ≤
          nbrCount G v L.A0 + nbrCount G v L.A1 + nbrCount G v L.B0 + nbrCount G v L.B1 +
            nbrCount G v L.RC := by
        exact_mod_cast (by omega)
      have a0 := upper_of_abs ((hL.pair_A 1 (by simp; omega)).2.2.2 v).2
      have b0 := upper_of_abs ((hL.pair_B).2.2.2 v).1
      have a1 := hL.deg_A1 v
      have b1 := hL.deg_B1 v
      have rc := (abs_le.mp (hL.deg_RC v)).2
      have hb : (nbrCount G v (L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1) ∪ L.RC) : ℝ) ≤ 3 * D + 2 * DC := by
        have : δ * D ≤ D / 2 := by nlinarith
        nlinarith
      calc (nbrCount G v (L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1) ∪ L.RC) : ℝ) * Real.log (Fintype.card V)
          ≤ (3 * D + 2 * DC) * Real.log (Fintype.card V) := mul_le_mul_of_nonneg_right hb hlogn
        _ ≤ _ := hlog)
  exact ⟨W, hW, hR⟩
lemma flex_step [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout V} {d : ℕ}
    {δ : ℝ} {s mR mQ m h T : ℕ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hL : L.IsGood G d δ s mR mQ m h T)
    (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 0 < d)
    (hQ : 11 * ((m + h : ℕ) : ℝ) ≤ δ * mQ)
    (hsize : 2 * (3 * (m + h) + s + 2 * mR) ≤ Fintype.card V)
    (W : Finset V) (hWsub : W ⊆ L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1) ∪ L.RC ∪ L.RU ∪ L.RV)
    (hR : IsHamiltonRouter G.Adj W (L.A0 ∪ L.A1) (L.B0 ∪ L.B1)) :
    ∃ (W' A1' : Finset V) (q : ℕ), IsHamiltonRouter G.Adj W' (L.A0 ∪ A1') (L.B0 ∪ L.B1) ∧
      A1' ⊆ L.A1 ∪ (L.Q1 ∪ L.Q2) ∧ A1'.card = h ∧
      (∀ v, nbrCount G v A1' ≤ nbrCount G v L.A1 + 1) ∧ W' ⊆ core L ∧
      Fintype.card V = W'.card + (m + h) * q ∧ W'.card ≤ 3 * (m + h) + s + 2 * mR := by
  have hdis := hL.disjoint
  have dj : ∀ i j, i < 9 → j < 9 → i ≠ j → Disjoint (L.block i) (L.block j) :=
    fun i j hi hj hij => hdis i j (by omega) (by omega) hij
  have hn : 0 < Fintype.card V := by omega
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨a, haA1⟩ : L.A1.Nonempty := Finset.card_pos.mp (by rw [hL.card_A1]; omega)
  have hk0 : (0 : ℝ) < ((m + h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + h)
  have hmQ : 0 < mQ := by
    by_contra h0
    have : mQ = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hQ
    linarith
  have hmQR : (0 : ℝ) < mQ := by exact_mod_cast hmQ
  set DQ : ℝ := (mQ : ℝ) / Fintype.card V * d with hDQ
  have hDQpos : 0 < DQ := mul_pos (div_pos hmQR hnR) hdR
  obtain ⟨x, hxQ1, hax⟩ : ∃ x ∈ L.Q1, G.Adj a x := by
    apply nbr_pos_exists
    have h1 := lower_of_abs ((hL.pair_Q.2.2.2 a).1)
    have h2 : (0 : ℝ) < (1 - δ / 100) * DQ := mul_pos (by linarith) hDQpos
    exact_mod_cast lt_of_lt_of_le h2 h1
  have hQcore : Disjoint (L.Q1 ∪ L.Q2) (L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1) ∪ L.RC ∪ L.RU ∪ L.RV) := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    and_intros
    all_goals first | exact dj 0 1 (by decide) (by decide) (by decide) | exact dj 0 2 (by decide) (by decide) (by decide) | exact dj 0 3 (by decide) (by decide) (by decide) | exact dj 0 4 (by decide) (by decide) (by decide) | exact dj 0 5 (by decide) (by decide) (by decide) | exact dj 0 6 (by decide) (by decide) (by decide) | exact dj 0 7 (by decide) (by decide) (by decide) | exact dj 0 8 (by decide) (by decide) (by decide) | exact dj 1 0 (by decide) (by decide) (by decide) | exact dj 1 2 (by decide) (by decide) (by decide) | exact dj 1 3 (by decide) (by decide) (by decide) | exact dj 1 4 (by decide) (by decide) (by decide) | exact dj 1 5 (by decide) (by decide) (by decide) | exact dj 1 6 (by decide) (by decide) (by decide) | exact dj 1 7 (by decide) (by decide) (by decide) | exact dj 1 8 (by decide) (by decide) (by decide) | exact dj 2 0 (by decide) (by decide) (by decide) | exact dj 2 1 (by decide) (by decide) (by decide) | exact dj 2 3 (by decide) (by decide) (by decide) | exact dj 2 4 (by decide) (by decide) (by decide) | exact dj 2 5 (by decide) (by decide) (by decide) | exact dj 2 6 (by decide) (by decide) (by decide) | exact dj 2 7 (by decide) (by decide) (by decide) | exact dj 2 8 (by decide) (by decide) (by decide) | exact dj 3 0 (by decide) (by decide) (by decide) | exact dj 3 1 (by decide) (by decide) (by decide) | exact dj 3 2 (by decide) (by decide) (by decide) | exact dj 3 4 (by decide) (by decide) (by decide) | exact dj 3 5 (by decide) (by decide) (by decide) | exact dj 3 6 (by decide) (by decide) (by decide) | exact dj 3 7 (by decide) (by decide) (by decide) | exact dj 3 8 (by decide) (by decide) (by decide) | exact dj 4 0 (by decide) (by decide) (by decide) | exact dj 4 1 (by decide) (by decide) (by decide) | exact dj 4 2 (by decide) (by decide) (by decide) | exact dj 4 3 (by decide) (by decide) (by decide) | exact dj 4 5 (by decide) (by decide) (by decide) | exact dj 4 6 (by decide) (by decide) (by decide) | exact dj 4 7 (by decide) (by decide) (by decide) | exact dj 4 8 (by decide) (by decide) (by decide) | exact dj 5 0 (by decide) (by decide) (by decide) | exact dj 5 1 (by decide) (by decide) (by decide) | exact dj 5 2 (by decide) (by decide) (by decide) | exact dj 5 3 (by decide) (by decide) (by decide) | exact dj 5 4 (by decide) (by decide) (by decide) | exact dj 5 6 (by decide) (by decide) (by decide) | exact dj 5 7 (by decide) (by decide) (by decide) | exact dj 5 8 (by decide) (by decide) (by decide) | exact dj 6 0 (by decide) (by decide) (by decide) | exact dj 6 1 (by decide) (by decide) (by decide) | exact dj 6 2 (by decide) (by decide) (by decide) | exact dj 6 3 (by decide) (by decide) (by decide) | exact dj 6 4 (by decide) (by decide) (by decide) | exact dj 6 5 (by decide) (by decide) (by decide) | exact dj 6 7 (by decide) (by decide) (by decide) | exact dj 6 8 (by decide) (by decide) (by decide) | exact dj 7 0 (by decide) (by decide) (by decide) | exact dj 7 1 (by decide) (by decide) (by decide) | exact dj 7 2 (by decide) (by decide) (by decide) | exact dj 7 3 (by decide) (by decide) (by decide) | exact dj 7 4 (by decide) (by decide) (by decide) | exact dj 7 5 (by decide) (by decide) (by decide) | exact dj 7 6 (by decide) (by decide) (by decide) | exact dj 7 8 (by decide) (by decide) (by decide) | exact dj 8 0 (by decide) (by decide) (by decide) | exact dj 8 1 (by decide) (by decide) (by decide) | exact dj 8 2 (by decide) (by decide) (by decide) | exact dj 8 3 (by decide) (by decide) (by decide) | exact dj 8 4 (by decide) (by decide) (by decide) | exact dj 8 5 (by decide) (by decide) (by decide) | exact dj 8 6 (by decide) (by decide) (by decide) | exact dj 8 7 (by decide) (by decide) (by decide)
  have hQQ : Disjoint L.Q1 L.Q2 := dj 3 4 (by omega) (by omega) (by omega)
  have hA1Q : Disjoint L.A1 (L.Q1 ∪ L.Q2) := by
    rw [Finset.disjoint_union_right]
    exact ⟨dj 6 3 (by omega) (by omega) (by omega), dj 6 4 (by omega) (by omega) (by omega)⟩
  have hA0Q : Disjoint L.A0 (L.Q1 ∪ L.Q2) := by
    rw [Finset.disjoint_union_right]
    exact ⟨dj 5 3 (by omega) (by omega) (by omega), dj 5 4 (by omega) (by omega) (by omega)⟩
  have hA01 : Disjoint L.A0 L.A1 := dj 5 6 (by omega) (by omega) (by omega)
  have hWc : W.card ≤ 2 * (m + h) + s + 2 * mR := by
    have e0 := Finset.card_le_card hWsub
    have e1 := Finset.card_union_le (L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1) ∪ L.RC ∪ L.RU) L.RV
    have e2 := Finset.card_union_le (L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1) ∪ L.RC) L.RU
    have e3 := Finset.card_union_le (L.A0 ∪ L.A1 ∪ (L.B0 ∪ L.B1)) L.RC
    have e4 := Finset.card_union_le (L.A0 ∪ L.A1) (L.B0 ∪ L.B1)
    have e5 := Finset.card_union_le L.A0 L.A1
    have e6 := Finset.card_union_le L.B0 L.B1
    have := hL.card_A0; have := hL.card_A1; have := hL.card_B0; have := hL.card_B1
    have := hL.card_RC; have := hL.card_RU; have := hL.card_RV
    omega
  set N : ℕ := Fintype.card V - W.card with hN
  set ℓ : ℕ := (N - 1) % (m + h) + 1 with hℓ
  set q : ℕ := (N - 1) / (m + h) with hq
  have hNq : N - 1 = (m + h) * q + (N - 1) % (m + h) := (Nat.div_add_mod _ _).symm
  have hℓk : ℓ ≤ m + h := by
    have := Nat.mod_lt (N - 1) (by omega : 0 < m + h)
    omega
  have hkmQ : m + h ≤ mQ := by
    have : ((m + h : ℕ) : ℝ) ≤ mQ := by nlinarith
    exact_mod_cast this
  have hcQ1 : L.Q1.card = mQ := hL.card_Q1
  have hcQ : (L.Q1 ∪ L.Q2).card = 2 * mQ := by
    rw [Finset.card_union_of_disjoint hQQ, hL.card_Q1, hL.card_Q2]; ring
  have hp : 0 < δ * DQ / (5 * (L.Q1.card : ℝ)) := by
    rw [hcQ1]; positivity
  have hdeg : ∀ v ∈ L.Q1 ∪ L.Q2,
      (nbrCount (bipGraph G L.Q1 L.Q2) v (L.Q1 ∪ L.Q2) : ℝ) ≤ (1 + δ / 100) * DQ := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · have := bip_nbr_le G L.Q1 L.Q2 hQQ v hv1
      calc (nbrCount (bipGraph G L.Q1 L.Q2) v (L.Q1 ∪ L.Q2) : ℝ) ≤ nbrCount G v L.Q2 := by
            exact_mod_cast this
        _ ≤ _ := upper_of_abs (hL.pair_Q.2.2.2 v).2
    · have := bip_nbr_le' G L.Q1 L.Q2 hQQ v hv2
      calc (nbrCount (bipGraph G L.Q1 L.Q2) v (L.Q1 ∪ L.Q2) : ℝ) ≤ nbrCount G v L.Q1 := by
            exact_mod_cast this
        _ ≤ _ := upper_of_abs (hL.pair_Q.2.2.2 v).1
  have h8 : 8 * ((1 + δ / 100) * DQ) * ℓ ≤
      δ * DQ / (5 * (L.Q1.card : ℝ)) * ((L.Q1 ∪ L.Q2).card : ℝ) ^ 2 := by
    rw [hcQ1, hcQ]
    have hℓr : (ℓ : ℝ) ≤ ((m + h : ℕ) : ℝ) := by exact_mod_cast hℓk
    have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
    have key : 8 * (1 + δ / 100) * ℓ ≤ 4 / 5 * δ * mQ := by nlinarith
    have e : δ * DQ / (5 * (mQ : ℝ)) * (((2 * mQ : ℕ)) : ℝ) ^ 2 = 4 / 5 * δ * mQ * DQ := by
      push_cast; field_simp; ring
    rw [e]
    calc 8 * ((1 + δ / 100) * DQ) * ℓ = (8 * (1 + δ / 100) * ℓ) * DQ := by ring
      _ ≤ (4 / 5 * δ * mQ) * DQ := mul_le_mul_of_nonneg_right key hDQpos.le
  obtain ⟨l0, hhead, hlen, hnd, hch, hsubQ⟩ :=
    long_path_cutdense (bipGraph G L.Q1 L.Q2) (L.Q1 ∪ L.Q2) _ _ hp hL.pair_Q.2.2.1 hdeg x
      (Finset.mem_union_left _ hxQ1) ℓ (by omega) (by rw [hcQ]; omega) h8
  have hl0W : ∀ y ∈ l0, y ∉ W := fun y hy hyW =>
    Finset.disjoint_left.mp hQcore (hsubQ y hy) (hWsub hyW)
  have hal0 : a ∉ l0 := fun ha => Finset.disjoint_left.mp hA1Q haA1 (hsubQ a ha)
  have hne : l0.reverse ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [List.length_reverse, hlen, List.length_nil] at this
    omega
  obtain ⟨a', ys, hys⟩ := List.exists_cons_of_ne_nil hne
  have ha'l0 : a' ∈ l0 := List.mem_reverse.mp (by rw [hys]; exact List.mem_cons_self)
  have ha'Q : a' ∈ L.Q1 ∪ L.Q2 := hsubQ a' ha'l0
  have hpath : IsRPath G.Adj a' a (l0.reverse ++ [a]) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨List.isChain_reverse.mpr (hch.imp fun u v huv =>
          (show G.Adj u v ∧ _ from huv).1.symm), List.isChain_singleton a, ?_⟩
      intro y hy z hz
      rw [List.getLast?_reverse, hhead] at hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      subst hy; subst hz
      exact hax.symm
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr hnd, List.nodup_singleton a, ?_⟩
      intro y hy z hz
      rw [List.mem_singleton] at hz
      subst hz
      intro e
      subst e
      exact hal0 (List.mem_reverse.mp hy)
    · rw [hys]; rfl
    · simp
  have havoid : ∀ y ∈ l0.reverse ++ [a], y ≠ a → y ∉ W := by
    intro y hy hya
    rcases List.mem_append.mp hy with h1 | h1
    · exact hl0W y (List.mem_reverse.mp h1)
    · exact absurd (List.mem_singleton.mp h1) hya
  have hR' := (router_extend G.Adj W (L.A0 ∪ L.A1) (L.B0 ∪ L.B1) hR).1 a a' (l0.reverse ++ [a])
    (Finset.mem_union_right _ haA1) hpath havoid
  have haA0 : a ∉ L.A0 := fun h' => Finset.disjoint_left.mp hA01 h' haA1
  have hA'eq : insert a' ((L.A0 ∪ L.A1).erase a) = L.A0 ∪ insert a' (L.A1.erase a) := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
    have : y ∈ L.A0 → y ≠ a := fun hy e => haA0 (e ▸ hy)
    tauto
  rw [hA'eq] at hR'
  have haW : a ∈ W := hR.1 (Finset.mem_union_right _ haA1)
  have hWeq : W ∪ (l0.reverse ++ [a]).toFinset = W ∪ l0.toFinset := by
    ext y
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_reverse,
      List.mem_singleton]
    constructor
    · rintro (h' | h' | rfl)
      exacts [Or.inl h', Or.inr h', Or.inl haW]
    · rintro (h' | h')
      exacts [Or.inl h', Or.inr (Or.inl h')]
  have hdisWl : Disjoint W l0.toFinset :=
    Finset.disjoint_right.mpr fun y hy => hl0W y (List.mem_toFinset.mp hy)
  have hcW' : (W ∪ (l0.reverse ++ [a]).toFinset).card = W.card + ℓ := by
    rw [hWeq, Finset.card_union_of_disjoint hdisWl, List.toFinset_card_of_nodup hnd, hlen]
  have ha'A1 : a' ∉ L.A1.erase a := fun h' =>
    Finset.disjoint_left.mp hA1Q (Finset.mem_of_mem_erase h') ha'Q
  refine ⟨W ∪ (l0.reverse ++ [a]).toFinset, insert a' (L.A1.erase a), q, hR', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_union_right _ ha'Q
    · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hy)
  · rw [Finset.card_insert_of_notMem ha'A1, Finset.card_erase_of_mem haA1, hL.card_A1]; omega
  · intro v
    exact (nbr_insert_le G v a' _).trans (Nat.add_le_add_right (nbr_mono G v (Finset.erase_subset _ _)) 1)
  · rw [hWeq]
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact sub_core1 L (hWsub hy)
    · exact sub_core2 L (hsubQ y (List.mem_toFinset.mp hy))
  · rw [hcW']
    have : W.card ≤ Fintype.card V := Finset.card_le_univ W
    omega
  · rw [hcW']; omega
end MHx_AS
open MildHamilton.Main
namespace MHx_AS
variable {V : Type} [DecidableEq V]
lemma main_core [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout V} {d : ℕ}
    {δ : ℝ} {s mR mQ m h T : ℕ}
    (hreg : G.IsRegularOfDegree d) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hL : L.IsGood G d δ s mR mQ m h T)
    (hm : 2 ≤ m) (hh : 1 ≤ h) (hd : 0 < d)
    (hTn : Fintype.card V ≤ (T + 2) * (m + h))
    (hsize : 2 * (3 * (m + h) + s + 2 * mR) ≤ Fintype.card V)
    (hE : δ / 10000 + ((3 * (m + h) + s + 2 * mR : ℕ) : ℝ) / Fintype.card V + (h : ℝ) / (m + h) ≤
      δ / 3100)
    (hlast : 2 * Real.log (Fintype.card V) + 2 ≤ δ * ((m : ℝ) / Fintype.card V * d) / 200)
    (W' A1' : Finset V) (q : ℕ)
    (hR' : IsHamiltonRouter G.Adj W' (L.A0 ∪ A1') (L.B0 ∪ L.B1))
    (hA1'sub : A1' ⊆ L.A1 ∪ (L.Q1 ∪ L.Q2)) (hA1'c : A1'.card = h)
    (hA1'nbr : ∀ v, nbrCount G v A1' ≤ nbrCount G v L.A1 + 1) (hW'core : W' ⊆ core L)
    (hnq : Fintype.card V = W'.card + (m + h) * q) (hW'c : W'.card ≤ 3 * (m + h) + s + 2 * mR) :
    G.IsHamiltonian := by
  have hdis := hL.disjoint
  have dj : ∀ i j, i < 9 → j < 9 → i ≠ j → Disjoint (L.block i) (L.block j) :=
    fun i j hi hj hij => hdis i j (by omega) (by omega) hij
  have hn : 0 < Fintype.card V := by omega
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlogn : 0 ≤ Real.log (Fintype.card V) := Real.log_nonneg (by exact_mod_cast hn)
  set D : ℝ := (m : ℝ) / Fintype.card V * d with hD
  have hDpos : 0 < D := mul_pos (div_pos hmR' hnR) hdR
  have hδD : 0 ≤ δ * D := mul_nonneg hδ.le hDpos.le
  have hcB : (L.B0 ∪ L.B1).card = m + h := by
    have e : Disjoint L.B0 L.B1 := dj 7 8 (by omega) (by omega) (by omega)
    rw [Finset.card_union_of_disjoint e, hL.card_B0, hL.card_B1]
  have hAsub : L.A0 ∪ A1' ⊆ W' := hR'.1
  have hBsub : L.B0 ∪ L.B1 ⊆ W' := hR'.2.1
  have hAB : Disjoint (L.A0 ∪ A1') (L.B0 ∪ L.B1) := hR'.2.2.1
  have hcA : (L.A0 ∪ A1').card = (L.B0 ∪ L.B1).card := hR'.2.2.2.1
  have hA0W : L.A0 ⊆ W' := Finset.union_subset_left hAsub
  have hA1'W : A1' ⊆ W' := Finset.union_subset_right hAsub
  have hB0W : L.B0 ⊆ W' := Finset.union_subset_left hBsub
  have hB1W : L.B1 ⊆ W' := Finset.union_subset_right hBsub
  have hW'2k : 2 * (m + h) ≤ W'.card := by
    have := Finset.card_le_card (Finset.union_subset hAsub hBsub)
    rw [Finset.card_union_of_disjoint hAB] at this
    omega
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, mul_zero] at hnq; omega
    · exact h0
  have hqT : q ≤ T := by
    have h1 : (m + h) * q ≤ (m + h) * T := by nlinarith
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hA0A1' : Disjoint L.A0 A1' := by
    refine Disjoint.mono_right hA1'sub ?_
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨dj 5 6 (by omega) (by omega) (by omega), dj 5 3 (by omega) (by omega) (by omega),
      dj 5 4 (by omega) (by omega) (by omega)⟩
  have hCW : ∀ i, 1 ≤ i → i ≤ q → Disjoint (L.C i) W' := fun i h1 h2 =>
    (C_disj_core L hdis i h1 (h2.trans hqT)).mono_right hW'core
  set Cs : Finset V := (Finset.Icc 1 q).biUnion L.C with hCs
  have hCsW : Disjoint Cs W' := by
    rw [hCs, Finset.disjoint_biUnion_left]
    intro i hi
    exact hCW i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hcCs : Cs.card = q * m := by
    rw [hCs, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun i hi => hL.card_C i (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hqT⟩))]
      simp
    · intro i hi j hj hij
      have hi' := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
      exact C_disj L hdis i j hi'.1 (hi'.2.trans hqT) hj'.1 (hj'.2.trans hqT) hij
  set P : Finset V := Finset.univ \ (W' ∪ Cs) with hP
  have hPS : Disjoint P (W' ∪ Cs) := Finset.sdiff_disjoint
  have hPW : Disjoint P W' := hPS.mono_right Finset.subset_union_left
  have hPCs : Disjoint P Cs := hPS.mono_right Finset.subset_union_right
  have hcP : P.card = q * h := by
    rw [hP, Finset.card_univ_diff, Finset.card_union_of_disjoint hCsW.symm, hcCs]
    have e : (m + h) * q = q * m + q * h := by ring
    omega
  set θ : ℝ := δ * D / 200 with hθdef
  have hθ : 2 * Real.log (Fintype.card V) + 1 ≤ θ := by linarith
  have hθ1 : 1 ≤ θ := by linarith
  have hmean : ∀ v, 7 * (nbrCount G v P : ℝ) ≤ θ * q := by
    intro v
    have hdj : Disjoint P (L.A0 ∪ L.B0 ∪ Cs) := by
      refine hPS.mono_right ?_
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · rcases Finset.mem_union.mp hy with hy | hy
        · exact Finset.mem_union_left _ (hA0W hy)
        · exact Finset.mem_union_left _ (hB0W hy)
      · exact Finset.mem_union_right _ hy
    have hsplit : nbrCount G v P + nbrCount G v (L.A0 ∪ L.B0 ∪ Cs) ≤ d := by
      rw [← nbr_union_disj G v P _ hdj, ← nbr_univ G d hreg v]
      exact nbr_mono G v (Finset.subset_univ _)
    have hpre := hL.deg_prefix q hqT v
    have hsplitR : (nbrCount G v P : ℝ) + nbrCount G v (L.A0 ∪ L.B0 ∪ Cs) ≤ d := by
      exact_mod_cast hsplit
    have htk : (Fintype.card V : ℝ) - ((3 * (m + h) + s + 2 * mR : ℕ) : ℝ) ≤ (q : ℝ) * (m + h) := by
      have e : (Fintype.card V : ℝ) = (W'.card : ℝ) + ((m : ℝ) + h) * q := by exact_mod_cast hnq
      have e2 : (W'.card : ℝ) ≤ ((3 * (m + h) + s + 2 * mR : ℕ) : ℝ) := by exact_mod_cast hW'c
      nlinarith
    have := arith_P (Fintype.card V) d m h q δ ((3 * (m + h) + s + 2 * mR : ℕ) : ℝ)
      (nbrCount G v P) hnR hdR.le hmR' (by positivity) hδ hδ2 (by positivity) (by positivity) htk hE
      (by linarith)
    rw [hθdef, hD]
    linarith
  obtain ⟨X, hX1, hX2, hX3, hX4⟩ := leftover_partition G P q h hq1 hcP θ hθ hmean
  have hXW : ∀ i ∈ Finset.Icc 1 q, Disjoint (X i) W' := fun i hi => hPW.mono_left (hX1 i hi).1
  have hCX : ∀ i ∈ Finset.Icc 1 q, ∀ j ∈ Finset.Icc 1 q, Disjoint (L.C i) (X j) := by
    intro i hi j hj
    have h1 : L.C i ⊆ Cs := Finset.subset_biUnion_of_mem L.C hi
    exact (hPCs.symm.mono_left h1).mono_right (hX1 j hj).1
  have hX4' : ∀ v, ∀ i ∈ Finset.Icc 1 q, (nbrCount G v (X i) : ℝ) ≤ δ * D / 100 := by
    intro v i hi
    have := hX4 v i hi
    rw [hθdef] at this
    linarith
  have hB1deg : ∀ v, (nbrCount G v L.B1 : ℝ) ≤ δ * D / 100 := by
    intro v
    have := hL.deg_B1 v
    linarith
  have hA1'deg : ∀ v, (nbrCount G v A1' : ℝ) ≤ δ * D / 100 := by
    intro v
    have h1 := hL.deg_A1 v
    have h2 : (nbrCount G v A1' : ℝ) ≤ nbrCount G v L.A1 + 1 := by exact_mod_cast hA1'nbr v
    linarith
  obtain ⟨Lay, hLay0, hLaym, hLayend⟩ : ∃ Lay : ℕ → Finset V, Lay 0 = L.B0 ∪ L.B1 ∧
      (∀ i, 1 ≤ i → i ≤ q → Lay i = L.C i ∪ X i) ∧ (∀ i, q < i → Lay i = L.A0 ∪ A1') :=
    ⟨fun i => if i = 0 then L.B0 ∪ L.B1 else if i ≤ q then L.C i ∪ X i else L.A0 ∪ A1', by simp,
      fun i h1 h2 => by simp [show i ≠ 0 by omega, h2],
      fun i h1 => by simp [show i ≠ 0 by omega, show ¬ i ≤ q by omega]⟩
  have hmatch : ∀ i ≤ q, ∃ g : ↥(Lay i) → ↥(Lay (i + 1)), Function.Bijective g ∧
      ∀ x : ↥(Lay i), G.Adj (x : V) (g x : V) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have h1 : (1 : ℕ) ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨le_rfl, hq1⟩
      exact transport G hLay0 (hLaym 1 le_rfl hq1)
        (lm G L.B0 (L.C 1) L.B1 (X 1) D δ hδ hδ2 hDpos (by rw [hL.card_B0]; omega) hL.pair_B
          (dj 7 8 (by omega) (by omega) (by omega))
          ((hXW 1 h1).symm.mono_left hB0W)
          ((hCW 1 le_rfl hq1).mono_right hB1W)
          (hCX 1 h1 1 h1)
          ((hXW 1 h1).symm.mono_left hB1W)
          (by rw [hL.card_B1, (hX1 1 h1).2])
          hB1deg (fun v => hX4' v 1 h1))
    · rcases lt_or_eq_of_le hi with hlt | rfl
      · have hi1 : i ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨hi0, hi⟩
        have hi2 : i + 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, hlt⟩
        exact transport G (hLaym i hi0 hi) (hLaym (i + 1) (by omega) hlt)
          (lm G (L.C i) (L.C (i + 1)) (X i) (X (i + 1)) D δ hδ hδ2 hDpos
            (by rw [hL.card_C i (Finset.mem_Icc.mpr ⟨hi0, hi.trans hqT⟩)]; omega)
            (hL.pair_C i (Finset.mem_Ico.mpr ⟨hi0, lt_of_lt_of_le hlt hqT⟩))
            (hCX i hi1 i hi1) (hCX i hi1 (i + 1) hi2) (hCX (i + 1) hi2 i hi1)
            (hCX (i + 1) hi2 (i + 1) hi2) (hX2 i hi1 (i + 1) hi2 (by omega))
            (by rw [(hX1 i hi1).2, (hX1 (i + 1) hi2).2])
            (fun v => hX4' v i hi1) (fun v => hX4' v (i + 1) hi2))
      · have hq : i ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨hi0, le_rfl⟩
        exact transport G (hLaym i hi0 le_rfl) (hLayend (i + 1) (by omega))
          (lm G (L.C i) L.A0 (X i) A1' D δ hδ hδ2 hDpos
            (by rw [hL.card_C i (Finset.mem_Icc.mpr ⟨hi0, hqT⟩)]; omega)
            (hL.pair_A i (Finset.mem_Icc.mpr ⟨hi0, hqT⟩))
            (hCX i hq i hq) ((hCW i hi0 le_rfl).mono_right hA1'W)
            ((hXW i hq).symm.mono_left hA0W) hA0A1' ((hXW i hq).mono_right hA1'W)
            (by rw [(hX1 i hq).2, hA1'c]) (fun v => hX4' v i hq) hA1'deg)
  have hfex : ∀ i, ∃ g : ↥(Lay i) → ↥(Lay (i + 1)), i ≤ q →
      (Function.Bijective g ∧ ∀ x : ↥(Lay i), G.Adj (x : V) (g x : V)) := by
    intro i
    by_cases hi : i ≤ q
    · obtain ⟨g, hg1, hg2⟩ := hmatch i hi
      exact ⟨g, fun _ => ⟨hg1, hg2⟩⟩
    · have e1 := hLayend i (by omega)
      have e2 := hLayend (i + 1) (by omega)
      exact ⟨fun x => ⟨x.1, (Finset.ext_iff.mp (e1.trans e2.symm) x.1).mp x.2⟩,
        fun h' => absurd h' hi⟩
  choose f hf using hfex
  have hend : ∀ i, (i = 0 ∨ q < i) → Lay i ⊆ W' := by
    rintro i (rfl | h')
    · rw [hLay0]; exact hBsub
    · rw [hLayend i h']; exact hAsub
  have hmid : ∀ i, 1 ≤ i → i ≤ q → Disjoint (Lay i) W' := by
    intro i h1 h2
    rw [hLaym i h1 h2, Finset.disjoint_union_left]
    exact ⟨hCW i h1 h2, hXW i (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩
  have hdisj : ∀ i j, i ≤ q + 1 → j ≤ q + 1 → i ≠ j → Disjoint (Lay i) (Lay j) := by
    intro i j hi hj hij
    by_cases hi' : 1 ≤ i ∧ i ≤ q
    · by_cases hj' : 1 ≤ j ∧ j ≤ q
      · have hi1 : i ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr hi'
        have hj1 : j ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr hj'
        rw [hLaym i hi'.1 hi'.2, hLaym j hj'.1 hj'.2, Finset.disjoint_union_left,
          Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨C_disj L hdis i j hi'.1 (hi'.2.trans hqT) hj'.1 (hj'.2.trans hqT) hij,
          hCX i hi1 j hj1⟩, ⟨(hCX j hj1 i hi1).symm, hX2 i hi1 j hj1 hij⟩⟩
      · exact (hmid i hi'.1 hi'.2).mono_right (hend j (by omega))
    · by_cases hj' : 1 ≤ j ∧ j ≤ q
      · exact ((hmid j hj'.1 hj'.2).mono_right (hend i (by omega))).symm
      · rcases (by omega : (i = 0 ∧ q < j) ∨ (q < i ∧ j = 0)) with ⟨rfl, hj2⟩ | ⟨hi2, rfl⟩
        · rw [hLay0, hLayend j hj2]; exact hAB.symm
        · rw [hLay0, hLayend i hi2]; exact hAB
  have hcover : ∀ v, v ∉ W' ↔ ∃ i, 1 ≤ i ∧ i ≤ q ∧ v ∈ Lay i := by
    intro v
    constructor
    · intro hv
      by_cases hvC : v ∈ Cs
      · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvC
        have hi' := Finset.mem_Icc.mp hi
        exact ⟨i, hi'.1, hi'.2, by rw [hLaym i hi'.1 hi'.2]; exact Finset.mem_union_left _ hvi⟩
      · have hvP : v ∈ P := by
          rw [hP, Finset.mem_sdiff, Finset.mem_union]
          exact ⟨Finset.mem_univ v, fun h' => h'.elim hv hvC⟩
        rw [← hX3] at hvP
        obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvP
        have hi' := Finset.mem_Icc.mp hi
        exact ⟨i, hi'.1, hi'.2, by rw [hLaym i hi'.1 hi'.2]; exact Finset.mem_union_right _ hvi⟩
    · rintro ⟨i, h1, h2, hv⟩ hvW
      exact Finset.disjoint_left.mp (hmid i h1 h2) hv hvW
  exact chain_hamiltonian G W' (L.A0 ∪ A1') (L.B0 ∪ L.B1) hR' q Lay hLay0
    (hLayend (q + 1) (by omega)) hdisj hcover f (fun i hi => (hf i hi).1)
    (fun i hi => (hf i hi).2) (by omega)
end MHx_AS
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ) (δ : ℝ) (L : Layout V) (s mR mQ m h T : ℕ),
      G.IsRegularOfDegree d → 0 < δ → δ ≤ 1 / 2 → L.IsGood G d δ s mR mQ m h T →
      2 ≤ m → 1 ≤ h → 1 ≤ T → 2 ≤ mR →
      ((m + h : ℕ) : ℝ) ≤ s / (100 * Real.log s) →
      134 ≤ (s : ℝ) / Fintype.card V * d →
      4 * mR ≤ Fintype.card V →
      (3 * ((m : ℝ) / Fintype.card V * d) + 2 * ((s : ℝ) / Fintype.card V * d)) *
          Real.log (Fintype.card V) ≤ c * δ ^ 2 * ((mR : ℝ) / Fintype.card V * d) →
      11 * ((m + h : ℕ) : ℝ) ≤ δ * mQ →
      Fintype.card V ≤ (T + 2) * (m + h) →
      2 * (3 * (m + h) + s + 2 * mR) ≤ Fintype.card V →
      δ / 10000 + ((3 * (m + h) + s + 2 * mR : ℕ) : ℝ) / Fintype.card V + (h : ℝ) / (m + h) ≤ δ / 3100 →
      2 * Real.log (Fintype.card V) + 2 ≤ δ * ((m : ℝ) / Fintype.card V * d) / 200 →
      G.IsHamiltonian := by
  obtain ⟨c, hc, H⟩ := router_lemma
  refine ⟨c, hc, ?_⟩
  intro V _ _ G _ d δ L s mR mQ m h T hreg hδ hδ2 hL hm hh hT hmR hks hDC h4 hlog hQ hTn hsize hE
    hlast
  have hn : 0 < Fintype.card V := by omega
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero, mul_zero, zero_div] at hlast
      have : 0 ≤ Real.log (Fintype.card V) := Real.log_nonneg (by exact_mod_cast hn)
      linarith
    · exact h0
  obtain ⟨W, hWsub, hR⟩ := MHx_AS.router_step c H hδ hδ2 hL hm hT hmR hd hn hks hDC h4 hlog
  obtain ⟨W', A1', q, hR', hA1'sub, hA1'c, hA1'nbr, hW'core, hnq, hW'c⟩ :=
    MHx_AS.flex_step hδ hδ2 hL hm hh hd hQ hsize W hWsub hR
  exact MHx_AS.main_core hreg hδ hδ2 hL hm hh hd hTn hsize hE hlast W' A1' q hR' hA1'sub hA1'c
    hA1'nbr hW'core hnq hW'c
