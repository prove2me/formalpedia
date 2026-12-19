-- Prove2me | solution 1 for ProperEqExtensive.Sec2.efpe_nfPerfect_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:48:33.13481+00:00
-- url     : https://prove2.me/submissions/4599effe-577d-4b89-9c05-a4275bde0cd8

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE
import Theorems.hex_d9.hex_2d.Thm_ProperEqExtensive_Sec21_expUtil_eq_U
import Theorems.hex_49.hex_fb.Thm_ProperEqExtensive_AppB_efpe_exists

noncomputable section

namespace ProperEqExtensive.DIS

open ProperEqExtensive

abbrev p1 : TFDP where
  m := 5
  k := 2
  root := 0
  parent := ![0, 1]
  dec := ![none, some 0, some 0, some 1, some 1]
  dec_eq_none_iff := by decide
  actions_nonempty := by decide
  depth := ![0, 1, 1, 2, 2]
  depth_lt := by decide



abbrev T : Fin 2 → TFDP := fun _ => p1

abbrev sq (s1 s2 : Fin 5) : ∀ i : Fin 2, Fin (T i).m
  | 0 => s1
  | 1 => s2

/-- Player 1: `A` (seq 1) then `a` (3) / `b` (4), or `B` (2). Player 2 (not observing):
`e` (1) then `c` (3) / `d` (4), or `f` (2). -/
abbrev game : EFG where
  n := 2
  T := T
  terms := [⟨![1, 1], sq 3 2⟩, ⟨![1, 1], sq 3 3⟩, ⟨![1, 0], sq 3 4⟩, ⟨![0, 1 / 2], sq 4 3⟩,
    ⟨![0, 1 / 2], sq 4 4⟩, ⟨![1, 0], sq 2 2⟩, ⟨![1, 0], sq 2 3⟩]

abbrev xstar : game.Profile := fun _ => ![1, 1, 0, 1, 0]

lemma erase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
lemma erase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

lemma uvec0 (x : game.Profile) :
    game.uvec 0 x = ![0, 0, x 1 2 + x 1 3, x 1 2 + x 1 3 + x 1 4, 0] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, erase0, List.filter, sq] <;> ring

lemma uvec1 (x : game.Profile) :
    game.uvec 1 x = ![0, 0, x 0 3, x 0 3 + x 0 4 / 2, x 0 4 / 2] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, erase1, List.filter, sq] <;> ring

section anc
variable (S : TFDP)
lemma anc_step {a b : Fin S.m} {j : Fin S.k} (h : S.dec b = some j) (hp : S.parent j = a) :
    S.Anc a b := Relation.ReflTransGen.single ⟨j, h, hp⟩

lemma anc_depth_le {a b : Fin S.m} (h : S.Anc a b) : S.depth a ≤ S.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (S.depth_lt _ j hj).le

lemma anc_cases {a b : Fin S.m} (h : S.Anc a b) (hne : a ≠ b) :
    ∃ j, S.dec b = some j ∧ S.Anc a (S.parent j) := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact ⟨j', hj', hd⟩

lemma not_anc_depth {a b : Fin S.m} (h : S.depth b < S.depth a) : ¬ S.Anc a b :=
  fun h' => absurd (anc_depth_le S h') (not_le.2 h)

lemma not_anc_eq {a b : Fin S.m} (hne : a ≠ b) (h : S.depth a = S.depth b) : ¬ S.Anc a b := by
  intro h'
  obtain ⟨j, hj, h2⟩ := anc_cases S h' hne
  have := anc_depth_le S h2
  have := S.depth_lt b j hj
  omega

lemma not_anc_up {a b : Fin S.m} {j : Fin S.k} (hd : S.dec b = some j) (hne : a ≠ b)
    (h : ¬ S.Anc a (S.parent j)) : ¬ S.Anc a b := by
  intro h'
  obtain ⟨j', hj', h2⟩ := anc_cases S h' hne
  rw [hd] at hj'; cases hj'
  exact h h2
end anc

open Classical in
lemma sub1 (σ : Fin 5) : Finset.univ.filter (fun τ => p1.Anc σ τ) =
    (![Finset.univ, {1, 3, 4}, {2}, {3}, {4}] : Fin 5 → Finset (Fin 5)) σ := by
  fin_cases σ <;> ext τ <;> fin_cases τ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Fin.isValue, iff_true, iff_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;>
    first
    | (apply iff_of_true; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (apply iff_of_false; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide)))


lemma acts1_0 : p1.acts 0 = {1, 2} := by decide
lemma acts1_1 : p1.acts 1 = {3, 4} := by decide

lemma W1 (u x : Fin 5 → ℝ) (σ : Fin 5) : p1.subVal u x σ =
    (∑ τ ∈ (![Finset.univ, {1, 3, 4}, {2}, {3}, {4}] : Fin 5 → Finset (Fin 5)) σ, u τ * x τ) / x σ := by
  unfold TFDP.subVal; rw [sub1]

lemma mem1 (x : Fin 5 → ℝ) (h0 : x 0 = 1) (e0 : x 0 = x 1 + x 2) (e1 : x 1 = x 3 + x 4)
    (hnn : ∀ σ, 0 ≤ x σ) : x ∈ p1.seqPoly := by
  refine ⟨h0, fun j => ?_, hnn⟩
  fin_cases j
  · show x 0 = ∑ σ ∈ p1.acts 0, x σ
    rw [acts1_0, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e0
  · show x 1 = ∑ σ ∈ p1.acts 1, x σ
    rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e1

section NF
open Classical NFGame

theorem U_update_eq_ip (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    Γ.U i (Function.update x i y) = ip (Γ.uvec i x) y := by
  unfold EFG.U EFG.uvec ip
  have hp : ∀ t : EFGTerm Γ.n Γ.T, (∏ j, Function.update x i y j (t.seq j)) =
      y (t.seq i) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j) := by
    intro t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hp]
  induction Γ.terms with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih]
    have : ∀ σ : Fin (Γ.T i).m,
        (((if decide (t.seq i = σ) = true then t :: L.filter (fun t => decide (t.seq i = σ))
            else L.filter (fun t => decide (t.seq i = σ))).map
          (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum) * y σ =
        (if t.seq i = σ then (t.pay i : ℝ) * (∏ j ∈ Finset.univ.erase i, x j (t.seq j)) * y σ else 0) +
          ((L.filter (fun t => decide (t.seq i = σ))).map
            (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum * y σ := by
      intro σ
      by_cases h : t.seq i = σ <;> simp [h, add_mul]
    rw [Finset.sum_congr rfl (fun σ _ => this σ), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring

theorem dev_eq_ip (Γ : EFG) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ) (i : Fin Γ.n) (a : ↥((Γ.T i).pure)) :
    Γ.toVGame.toNF.devUtil i a π =
      ip (Γ.uvec i (fun j => Γ.toVGame.expect π j)) (a : Fin (Γ.T i).m → ℝ) := by
  rw [← U_update_eq_ip]
  unfold NFGame.devUtil
  rw [Sec21.expUtil_eq_U]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    unfold VGame.expect
    simp only [Function.update_self, pureMixed]
    refine (Fintype.sum_eq_single a (fun b hb => ?_)).trans ?_
    · rw [ite_smul, if_neg (by exact hb), zero_smul]
    · rw [ite_smul, if_pos (by rfl), one_smul]
  · simp only [Function.update_of_ne hj]
    unfold VGame.expect
    simp [hj]

lemma pure_facts (S : TFDP) {s : Fin S.m → ℝ} (hs : s ∈ S.pure) :
    s ∈ S.seqPoly ∧ ∀ σ, s σ = 0 ∨ s σ = 1 := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hs
  refine ⟨(Finset.mem_filter.1 hb).2, fun σ => ?_⟩
  unfold TFDP.toReal
  split <;> simp

lemma vAa_mem : (![1, 1, 0, 1, 0] : Fin 5 → ℝ) ∈ p1.pure := by
  have e : p1.toReal ![true, true, false, true, false] = ![1, 1, 0, 1, 0] := by
    funext σ; fin_cases σ <;> simp [TFDP.toReal]
  refine Finset.mem_image.2 ⟨![true, true, false, true, false], Finset.mem_filter.2
    ⟨Finset.mem_univ _, ?_⟩, e⟩
  rw [e]
  exact mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)

lemma vB_mem : (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ∈ p1.pure := by
  have e : p1.toReal ![true, false, true, false, false] = ![1, 0, 1, 0, 0] := by
    funext σ; fin_cases σ <;> simp [TFDP.toReal]
  refine Finset.mem_image.2 ⟨![true, false, true, false, false], Finset.mem_filter.2
    ⟨Finset.mem_univ _, ?_⟩, e⟩
  rw [e]
  exact mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)

lemma vAb_mem : (![1, 1, 0, 0, 1] : Fin 5 → ℝ) ∈ p1.pure := by
  have e : p1.toReal ![true, true, false, false, true] = ![1, 1, 0, 0, 1] := by
    funext σ; fin_cases σ <;> simp [TFDP.toReal]
  refine Finset.mem_image.2 ⟨![true, true, false, false, true], Finset.mem_filter.2
    ⟨Finset.mem_univ _, ?_⟩, e⟩
  rw [e]
  exact mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)

lemma flows (s : Fin 5 → ℝ) (hs : s ∈ p1.pure) : s 0 = 1 ∧ s 0 = s 1 + s 2 ∧ s 1 = s 3 + s 4 ∧
    (∀ σ, s σ = 0 ∨ s σ = 1) := by
  have h := pure_facts p1 hs
  refine ⟨h.1.1, ?_, ?_, h.2⟩
  · have := h.1.2.1 0
    rw [acts1_0, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    exact this
  · have := h.1.2.1 1
    rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    exact this

lemma V0_eq : p1.pure = {![1, 0, 1, 0, 0], ![1, 1, 0, 1, 0], ![1, 1, 0, 0, 1]} := by
  ext s
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hs
    obtain ⟨h0, h01, h13, hb⟩ := flows s hs
    rcases hb 1 with h1 | h1 <;> rcases hb 2 with h2 | h2 <;> rcases hb 3 with h3 | h3 <;>
      rcases hb 4 with h4 | h4 <;> (try linarith) <;>
      first
      | (left; funext σ; fin_cases σ <;> simp [h0, h1, h2, h3, h4] <;> done)
      | (right; left; funext σ; fin_cases σ <;> simp [h0, h1, h2, h3, h4] <;> done)
      | (right; right; funext σ; fin_cases σ <;> simp [h0, h1, h2, h3, h4] <;> done)
  · rintro (rfl | rfl | rfl)
    · exact vB_mem
    · exact vAa_mem
    · exact vAb_mem

/-- the trembling weights -/
def wt (δ : ℝ) (v : Fin 5 → ℝ) : ℝ := if v = ![1, 1, 0, 1, 0] then 1 - 2 * δ else δ

lemma ne12 : (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ≠ ![1, 1, 0, 1, 0] := by
  intro h; have := congrFun h 1; simp at this
lemma ne13 : (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ≠ ![1, 1, 0, 0, 1] := by
  intro h; have := congrFun h 1; simp at this
lemma ne23 : (![1, 1, 0, 1, 0] : Fin 5 → ℝ) ≠ ![1, 1, 0, 0, 1] := by
  intro h; have := congrFun h 3; simp at this

abbrev vB : Fin 5 → ℝ := ![1, 0, 1, 0, 0]
abbrev vAa : Fin 5 → ℝ := ![1, 1, 0, 1, 0]
abbrev vAb : Fin 5 → ℝ := ![1, 1, 0, 0, 1]

def sB (i : Fin 2) : ↥(game.toVGame.V i) := ⟨vB, vB_mem⟩
def sAa (i : Fin 2) : ↥(game.toVGame.V i) := ⟨vAa, vAa_mem⟩
def sAb (i : Fin 2) : ↥(game.toVGame.V i) := ⟨vAb, vAb_mem⟩

lemma cases3 (i : Fin 2) (s : ↥(game.toVGame.V i)) : s = sB i ∨ s = sAa i ∨ s = sAb i := by
  have h : (s : Fin 5 → ℝ) ∈ ({vB, vAa, vAb} : Finset (Fin 5 → ℝ)) := by
    rw [← V0_eq]; exact s.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  · left; exact Subtype.ext h
  · right; left; exact Subtype.ext h
  · right; right; exact Subtype.ext h

lemma sum3 (i : Fin 2) (g : ↥(game.toVGame.V i) → ℝ) :
    ∑ s, g s = g (sB i) + g (sAa i) + g (sAb i) := by
  set F : (Fin 5 → ℝ) → ℝ := fun v => if h : v ∈ p1.pure then g ⟨v, h⟩ else 0 with hF
  have e : ∀ s : ↥(game.toVGame.V i), g s = F (s : Fin 5 → ℝ) := by
    intro s
    simp only [hF]
    rw [dif_pos (show ((s : Fin 5 → ℝ)) ∈ p1.pure from s.2)]
  rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_coe_sort (game.toVGame.V i) F]
  show ∑ v ∈ p1.pure, F v = _
  rw [V0_eq, Finset.sum_insert (by simp [ne12, ne13]), Finset.sum_insert (by simp [ne23]),
    Finset.sum_singleton, ← add_assoc]
  simp only [hF, sB, sAa, sAb]
  rw [dif_pos vB_mem, dif_pos vAa_mem, dif_pos vAb_mem]

lemma expect3 (π : ∀ j, ↥(game.toVGame.V j) → ℝ) (i : Fin 2) (σ : Fin 5) :
    game.toVGame.expect π i σ =
      π i (sB i) * vB σ + π i (sAa i) * vAa σ + π i (sAb i) * vAb σ := by
  unfold VGame.expect
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact sum3 i (fun s => π i s * (s : Fin 5 → ℝ) σ)

lemma dev0 (π : ∀ j, ↥(game.toVGame.V j) → ℝ) (a : ↥(game.toVGame.V 0)) :
    game.toVGame.toNF.devUtil 0 a π =
      (a : Fin 5 → ℝ) 2 * (game.toVGame.expect π 1 2 + game.toVGame.expect π 1 3) +
      (a : Fin 5 → ℝ) 3 * (game.toVGame.expect π 1 2 + game.toVGame.expect π 1 3 +
        game.toVGame.expect π 1 4) := by
  have h := dev_eq_ip game π 0 a
  rw [h, uvec0]
  simp [ip, Fin.sum_univ_five]
  ring

lemma dev1 (π : ∀ j, ↥(game.toVGame.V j) → ℝ) (a : ↥(game.toVGame.V 1)) :
    game.toVGame.toNF.devUtil 1 a π =
      (a : Fin 5 → ℝ) 2 * game.toVGame.expect π 0 3 +
      (a : Fin 5 → ℝ) 3 * (game.toVGame.expect π 0 3 + game.toVGame.expect π 0 4 / 2) +
      (a : Fin 5 → ℝ) 4 * (game.toVGame.expect π 0 4 / 2) := by
  have h := dev_eq_ip game π 1 a
  rw [h, uvec1]
  simp [ip, Fin.sum_univ_five]
  ring

lemma seqflows (x : Fin 5 → ℝ) (hx : x ∈ p1.seqPoly) :
    x 0 = 1 ∧ x 0 = x 1 + x 2 ∧ x 1 = x 3 + x 4 := by
  refine ⟨hx.1, ?_, ?_⟩
  · have := hx.2.1 0
    rw [acts1_0, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    exact this
  · have := hx.2.1 1
    rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    exact this

lemma sv1 (a b c : ℝ) (x : Fin 5 → ℝ) :
    p1.subVal ![0, 0, a, b, c] x 1 = (b * x 3 + c * x 4) / x 1 := by
  rw [W1]; simp [Finset.sum_insert]

lemma sv2 (a b c : ℝ) (x : Fin 5 → ℝ) (h : 0 < x 2) :
    p1.subVal ![0, 0, a, b, c] x 2 = a := by
  rw [W1]; simp; field_simp

open Filter Topology in
lemma not_efpe : ¬ game.IsExtPerfectEq xstar := by
  rintro ⟨xt, εt, hpos, hε, hx, hbr⟩
  have hc : ∀ i σ, Tendsto (fun t => xt t i σ) atTop (𝓝 (xstar i σ)) :=
    fun i σ => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hx i) σ
  have e1 : ∀ᶠ t in atTop, εt t < 1 / 4 := hε.eventually (gt_mem_nhds (by norm_num))
  have e2 : ∀ᶠ t in atTop, 1 / 2 < xt t 0 1 :=
    (hc 0 1).eventually (lt_mem_nhds (by simp; norm_num))
  have e3 : ∀ᶠ t in atTop, 3 / 4 < xt t 0 3 :=
    (hc 0 3).eventually (lt_mem_nhds (by simp; norm_num))
  have e4 : ∀ᶠ t in atTop, 1 / 2 < xt t 1 1 :=
    (hc 1 1).eventually (lt_mem_nhds (by simp; norm_num))
  obtain ⟨t, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and e4))).exists
  obtain ⟨m0, f0, c0⟩ := hbr t 0
  obtain ⟨m1, f1, c1⟩ := hbr t 1
  have u0 : game.uvec 0 (xt t) = ![0, 0, xt t 1 2 + xt t 1 3, xt t 1 2 + xt t 1 3 + xt t 1 4, 0] :=
    uvec0 _
  have u1 : game.uvec 1 (xt t) = ![0, 0, xt t 0 3, xt t 0 3 + xt t 0 4 / 2, xt t 0 4 / 2] :=
    uvec1 _
  rw [u0] at c0
  rw [u1] at c1
  obtain ⟨x0, x01, x13⟩ := seqflows (xt t 0) m0
  obtain ⟨y0, y01, y13⟩ := seqflows (xt t 1) m1
  have hR : ¬ (p1.subVal ![0, 0, xt t 1 2 + xt t 1 3, xt t 1 2 + xt t 1 3 + xt t 1 4, 0] (xt t 0) 1 <
      p1.subVal ![0, 0, xt t 1 2 + xt t 1 3, xt t 1 2 + xt t 1 3 + xt t 1 4, 0] (xt t 0) 2) := by
    intro h
    have := c0 0 1 (by rw [acts1_0]; simp) 2 (by rw [acts1_0]; simp) h
    change xt t 0 1 ≤ εt t * xt t 0 0 at this
    rw [x0] at this
    linarith
  have hX : ¬ (p1.subVal ![0, 0, xt t 0 3, xt t 0 3 + xt t 0 4 / 2, xt t 0 4 / 2] (xt t 1) 1 <
      p1.subVal ![0, 0, xt t 0 3, xt t 0 3 + xt t 0 4 / 2, xt t 0 4 / 2] (xt t 1) 2) := by
    intro h
    have := c1 0 1 (by rw [acts1_0]; simp) 2 (by rw [acts1_0]; simp) h
    change xt t 1 1 ≤ εt t * xt t 1 0 at this
    rw [y0] at this
    linarith
  rw [sv1, sv2 _ _ _ _ (f0 2), not_lt, le_div_iff₀ (f0 1)] at hR
  rw [sv1, sv2 _ _ _ _ (f1 2), not_lt, le_div_iff₀ (f1 1)] at hX
  have p4 := f0 4
  have q4 := f1 4
  have q3 := f1 3
  have x1le : xt t 0 1 ≤ 1 := by have := f0 2; linarith
  have A1 : xt t 0 4 ≤ xt t 1 4 := by nlinarith
  have hy1 : xt t 1 1 ≤ 1 := by have := f1 2; linarith
  have B : xt t 0 3 * xt t 1 4 ≤ xt t 0 4 / 2 * xt t 1 1 := by
    rw [y13] at hX ⊢; nlinarith [hX]
  have A2 : xt t 0 3 * xt t 1 4 ≤ xt t 0 4 / 2 :=
    le_trans B (mul_le_of_le_one_right (by linarith) hy1)
  have A3 : xt t 0 3 * xt t 0 4 ≤ xt t 0 4 / 2 :=
    le_trans (mul_le_mul_of_nonneg_left A1 (by linarith)) A2
  nlinarith

@[simp] lemma cB (i : Fin 2) (σ : Fin 5) : ((sB i : ↥(game.toVGame.V i)) : Fin 5 → ℝ) σ = vB σ := rfl
@[simp] lemma cAa (i : Fin 2) (σ : Fin 5) : ((sAa i : ↥(game.toVGame.V i)) : Fin 5 → ℝ) σ = vAa σ := rfl
@[simp] lemma cAb (i : Fin 2) (σ : Fin 5) : ((sAb i : ↥(game.toVGame.V i)) : Fin 5 → ℝ) σ = vAb σ := rfl

/-- strict dominance of the plan `Aa` (resp. `ec`) against fully mixed opponents -/
lemma strict (π : ∀ j, ↥(game.toVGame.V j) → ℝ) (hπ : ∀ j s, 0 < π j s)
    (hsum : ∀ j, ∑ s, π j s = 1) (i : Fin 2) (s : ↥(game.toVGame.V i)) (hs : s ≠ sAa i) :
    game.toVGame.toNF.devUtil i s π < game.toVGame.toNF.devUtil i (sAa i) π := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have h1 := hsum 1
    rw [sum3] at h1
    have hp := hπ 1 (sAb 1)
    rw [dev0, dev0, expect3, expect3, expect3]
    rcases cases3 0 s with rfl | rfl | rfl
    · simp; linarith
    · exact absurd rfl hs
    · simp; linarith [hπ 1 (sB 1), hπ 1 (sAa 1)]
  · have hp := hπ 0 (sAb 0)
    have hq := hπ 0 (sAa 0)
    rw [dev1, dev1, expect3, expect3]
    rcases cases3 1 s with rfl | rfl | rfl
    · simp; linarith
    · exact absurd rfl hs
    · simp; linarith

open Filter Topology in
lemma nf_unique (x : game.Profile) (h : ∃ π : ∀ i, ↥(game.toVGame.V i) → ℝ,
    game.toVGame.toNF.IsPerfectEq π ∧ ∀ i, x i = game.toVGame.expect π i) : x = xstar := by
  obtain ⟨π, ⟨πt, εt, hpos, hε, hπ, hperf⟩, hx⟩ := h
  have hc : ∀ i s, Tendsto (fun t => πt t i s) atTop (𝓝 (π i s)) :=
    fun i s => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hπ i) s
  have hdom : ∀ i, ∀ s, s ≠ sAa i → π i s = 0 := by
    intro i s hs
    have hle : ∀ t, πt t i s ≤ εt t := fun t =>
      (hperf t i).2 s (sAa i) (strict (πt t) (fun j s => (hperf t j).1.1 s)
        (fun j => (hperf t j).1.2) i s hs)
    have hge : ∀ t, 0 ≤ πt t i s := fun t => ((hperf t i).1.1 s).le
    exact le_antisymm (le_of_tendsto_of_tendsto' (hc i s) hε hle) (ge_of_tendsto' (hc i s) hge)
  have hs1 : ∀ i, ∑ s, π i s = 1 := by
    intro i
    have : Tendsto (fun t => ∑ s, πt t i s) atTop (𝓝 (∑ s, π i s)) :=
      tendsto_finset_sum _ (fun s _ => hc i s)
    exact tendsto_nhds_unique (this.congr (fun t => (hperf t i).1.2)) tendsto_const_nhds
  have hB : ∀ i, sB i ≠ sAa i := fun i h => ne12 (congrArg Subtype.val h)
  have hAb : ∀ i, sAb i ≠ sAa i := fun i h => ne23 (congrArg Subtype.val h).symm
  funext i σ
  rw [hx i, expect3]
  have h1 := hs1 i
  rw [sum3, hdom i _ (hB i), hdom i _ (hAb i)] at h1
  rw [hdom i _ (hB i), hdom i _ (hAb i)]
  have : π i (sAa i) = 1 := by linarith
  rw [this]
  simp

open Filter Topology in
lemma nf_exists : ∃ π : ∀ i, ↥(game.toVGame.V i) → ℝ,
    game.toVGame.toNF.IsPerfectEq π ∧ ∀ i, xstar i = game.toVGame.expect π i := by
  set εt : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 1) with hεt
  have hpos : ∀ t, 0 < εt t := fun t => by simp only [hεt]; positivity
  have hle : ∀ t, εt t ≤ 1 := by
    intro t; simp only [hεt]
    rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg t : (0:ℝ) ≤ t); linarith
  have hlim : Tendsto εt atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have wB : ∀ δ, wt δ vB = δ := fun δ => by unfold wt; simp [ne12]
  have wAa : ∀ δ, wt δ vAa = 1 - 2 * δ := fun δ => by unfold wt; simp
  have wAb : ∀ δ, wt δ vAb = δ := fun δ => by unfold wt; simp [ne23.symm]
  refine ⟨fun _ s => wt 0 s, ⟨fun t _ s => wt (εt t / 4) s, εt, hpos, hlim, ?_, fun t i => ?_⟩, ?_⟩
  · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun s => ?_
    unfold wt
    by_cases h : (s : Fin 5 → ℝ) = ![1, 1, 0, 1, 0]
    · simp only [h, if_true]
      have := ((hlim.div_const 4).const_mul 2).const_sub 1
      simpa using this
    · simp only [h, if_false]
      simpa using hlim.div_const 4
  · have he := hpos t
    have he1 := hle t
    have hmix : ∀ j, IsFullyMixed (fun s : ↥(game.toVGame.V j) => wt (εt t / 4) (s : Fin 5 → ℝ)) := by
      intro j
      refine ⟨fun s => ?_, ?_⟩
      · show 0 < wt (εt t / 4) (s : Fin 5 → ℝ)
        unfold wt; split_ifs <;> linarith
      · show ∑ s : ↥(game.toVGame.V j), wt (εt t / 4) (s : Fin 5 → ℝ) = 1
        rw [sum3]; simp only [cB, cAa, cAb]
        show wt (εt t / 4) vB + wt (εt t / 4) vAa + wt (εt t / 4) vAb = 1
        rw [wB, wAa, wAb]; ring
    refine ⟨hmix i, fun a a' hlt => ?_⟩
    show wt (εt t / 4) a ≤ εt t
    by_cases ha : a = sAa i
    · exfalso
      rw [ha] at hlt
      by_cases ha' : a' = sAa i
      · rw [ha'] at hlt; exact lt_irrefl _ hlt
      · have := strict (fun _ s => wt (εt t / 4) (s : Fin 5 → ℝ)) (fun j s => (hmix j).1 s)
          (fun j => (hmix j).2) i a' ha'
        linarith
    · have : (a : Fin 5 → ℝ) ≠ ![1, 1, 0, 1, 0] := fun h => ha (Subtype.ext h)
      unfold wt; rw [if_neg this]; linarith
  · intro i
    funext σ
    rw [expect3]
    simp only [sB, sAa, sAb]
    rw [wB, wAa, wAb]
    simp

end NF

end ProperEqExtensive.DIS

open ProperEqExtensive in
theorem solution :
    ∃ Γ : EFG, (∃ x : Γ.Profile, Γ.IsExtPerfectEq x) ∧
      (∃ x : Γ.Profile, ∃ π : ∀ i, ↥(Γ.toVGame.V i) → ℝ,
          Γ.toVGame.toNF.IsPerfectEq π ∧ ∀ i, x i = Γ.toVGame.expect π i) ∧
      ∀ x : Γ.Profile, Γ.IsExtPerfectEq x →
        ¬ ∃ π : ∀ i, ↥(Γ.toVGame.V i) → ℝ,
          Γ.toVGame.toNF.IsPerfectEq π ∧ ∀ i, x i = Γ.toVGame.expect π i := by
  refine ⟨ProperEqExtensive.DIS.game, ProperEqExtensive.AppB.efpe_exists _,
    ⟨_, ProperEqExtensive.DIS.nf_exists⟩, fun x hx hnf => ?_⟩
  have := ProperEqExtensive.DIS.nf_unique x hnf
  subst this
  exact ProperEqExtensive.DIS.not_efpe hx
