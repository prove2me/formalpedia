-- Prove2me | solution 1 for HalfIndMatch.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:19:31.324505+00:00
-- url     : https://prove2.me/submissions/9e034e00-6d1b-49db-8a2d-0721f5ec016e

import Mathlib
import Definitions.hex_02.hex_59.Def_LPCommunity_SBMRecovery_Setting
import Definitions.hex_c1.hex_a3.Def_HalfIndMatch_Rset

open LPCommunity.SBMRecovery
open HalfIndMatch
open scoped Classical

namespace Eq4Aux

noncomputable def U (n : ℕ) : Finset (Sym2 (Fin n)) := Finset.univ.filter fun e => ¬ e.IsDiag

noncomputable def wt {n : ℕ} (p : ℝ) (X F : Finset (Sym2 (Fin n))) : ℝ :=
  ∏ e ∈ X, if e ∈ F then p else 1 - p

def gr {n : ℕ} (F : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (↑F)

lemma gr_adj {n : ℕ} (F : Finset (Sym2 (Fin n))) (a b : Fin n) :
    (gr F).Adj a b ↔ s(a, b) ∈ F ∧ a ≠ b := by
  simp [gr]

lemma U_eq (n : ℕ) : U n = (pairs n).image (fun q => s(q.1, q.2)) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [U, pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Sym2.mk_isDiag_iff, Prod.exists, Sym2.eq_iff]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h with h1 | h1
      · exact ⟨a, b, h1, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, a, h1, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨x, y, hxy, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact ne_of_lt hxy
      · exact ne_of_gt hxy

lemma clamp_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : clamp01 p = p := by
  unfold clamp01
  rw [min_eq_right hp1, max_eq_right hp0]

lemma edgeWeight_eq {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : SimpleGraph (Fin n)) :
    edgeWeight G (fun _ _ => p) = wt p (U n) G.edgeFinset := by
  unfold edgeWeight wt
  rw [U_eq, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro q _
    simp [clamp_eq p hp0 hp1]
  · intro q hq q' hq' h
    simp only [pairs, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; rw [h1, h2] at hq; exact lt_asymm hq hq'

lemma gr_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) : gr G.edgeFinset = G := by
  ext a b
  rw [gr_adj]
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩

lemma edgeFinset_gr {n : ℕ} (F : Finset (Sym2 (Fin n))) (hF : F ⊆ U n) :
    (gr F).edgeFinset = F := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, gr_adj]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      have := hF h
      simpa [U] using this

lemma erProb_eq {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : SimpleGraph (Fin n) → Prop) :
    erProb n p E = ∑ F ∈ (U n).powerset, wt p (U n) F * (if E (gr F) then 1 else 0) := by
  unfold erProb
  refine Finset.sum_nbij' (fun G => G.edgeFinset) (fun F => gr F) ?_ ?_ ?_ ?_ ?_
  · intro G _
    rw [Finset.mem_powerset]
    intro e he
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)
  · intro F _; exact Finset.mem_univ _
  · intro G _; exact gr_edgeFinset G
  · intro F hF; exact edgeFinset_gr F (Finset.mem_powerset.1 hF)
  · intro G _
    rw [gr_edgeFinset, edgeWeight_eq p hp0 hp1]

lemma sum_insert_step {n : ℕ} (p : ℝ) (X : Finset (Sym2 (Fin n))) (a : Sym2 (Fin n))
    (ha : a ∉ X) (φ : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ F ∈ (insert a X).powerset, wt p (insert a X) F * φ F =
      ∑ F ∈ X.powerset, wt p X F * ((1 - p) * φ F + p * φ (insert a F)) := by
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F hF
  have hF' := Finset.mem_powerset.1 hF
  have haF : a ∉ F := fun h => ha (hF' h)
  unfold wt
  rw [Finset.prod_insert ha, Finset.prod_insert ha, if_neg haF, if_pos (Finset.mem_insert_self _ _)]
  have : ∏ e ∈ X, (if e ∈ insert a F then p else 1 - p) = ∏ e ∈ X, if e ∈ F then p else 1 - p := by
    apply Finset.prod_congr rfl
    intro e he
    have : e ≠ a := fun h => ha (h ▸ he)
    simp [this]
  rw [this]
  ring

lemma sum_reduce {n : ℕ} (p : ℝ) (X : Finset (Sym2 (Fin n))) (φ : Finset (Sym2 (Fin n)) → ℝ)
    (hφ : ∀ a, a ∉ X → ∀ F, φ (insert a F) = φ F) (D : Finset (Sym2 (Fin n))) :
    Disjoint D X →
    ∑ F ∈ (D ∪ X).powerset, wt p (D ∪ X) F * φ F = ∑ F ∈ X.powerset, wt p X F * φ F := by
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | insert a D ha ih =>
    intro hd
    rw [Finset.disjoint_insert_left] at hd
    rw [Finset.insert_union, sum_insert_step p _ a (by simp [ha, hd.1]), ← ih hd.2]
    apply Finset.sum_congr rfl
    intro F _
    rw [hφ a hd.1]
    ring

lemma wt_eq {n : ℕ} (p : ℝ) (X F : Finset (Sym2 (Fin n))) (hF : F ⊆ X) :
    wt p X F = p ^ F.card * (1 - p) ^ (X.card - F.card) := by
  unfold wt
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : X.filter (fun e => e ∈ F) = F := by
    ext e; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hF h, h⟩⟩
  have h2 : X.filter (fun e => e ∉ F) = X \ F := by
    ext e; simp
  rw [h1, h2, Finset.card_sdiff_of_subset hF]


noncomputable def PS {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ S

lemma mem_PS {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    s(a, b) ∈ PS S ↔ a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  simp [PS]

lemma PS_card {n : ℕ} (S : Finset (Fin n)) : (PS S).card = S.card.choose 2 := by
  rw [← Sym2.card_image_offDiag]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_PS]
    simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists, Function.uncurry_apply_pair, Sym2.eq_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨a, b, ⟨h2, h3, h1⟩, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨x, y, ⟨h2, h3, h1⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h1.symm, h3, h2⟩

/-- combinatorial perfectness -/
def Perf {n : ℕ} (F : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, ∃! w, w ∈ S ∧ s(v, w) ∈ F ∧ v ≠ w

lemma perf_iff {n : ℕ} (F : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) :
    IsPerfectOn (gr F) S ↔ Perf F S := by
  unfold IsPerfectOn Perf
  simp only [gr_adj]

noncomputable def PM {n : ℕ} (S : Finset (Fin n)) : Finset (Finset (Sym2 (Fin n))) :=
  (PS S).powerset.filter fun F => Perf F S

lemma mem_PM {n : ℕ} (S : Finset (Fin n)) (F : Finset (Sym2 (Fin n))) :
    F ∈ PM S ↔ F ⊆ PS S ∧ Perf F S := by
  simp [PM]

lemma PS_mono {n : ℕ} {S T : Finset (Fin n)} (h : S ⊆ T) : PS S ⊆ PS T := by
  intro e he
  simp only [PS, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact ⟨he.1, fun x hx => h (he.2 x hx)⟩

lemma decomp {n : ℕ} (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S) :
    PM S = (S.erase v).biUnion
      (fun w => (PM ((S.erase v).erase w)).image (insert s(v, w))) := by
  ext F
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
  constructor
  · intro hF
    rw [mem_PM] at hF
    obtain ⟨hF, hP⟩ := hF
    obtain ⟨w, ⟨hwS, hvw, hne⟩, huniq⟩ := hP v hv
    have T : ∀ a b, s(a, b) ∈ F → a ≠ b → a ∈ S → b ∈ S → (a = v → b = w) ∧ (a = w → b = v) := by
      intro a b hab hne' ha hb
      constructor
      · rintro rfl
        exact huniq b ⟨hb, hab, hne'⟩
      · rintro rfl
        obtain ⟨z, _, hz⟩ := hP a ha
        rw [hz b ⟨hb, hab, hne'⟩, hz v ⟨hv, Sym2.eq_swap ▸ hvw, hne.symm⟩]
    refine ⟨w, ⟨hne.symm, hwS⟩, F.erase s(v, w), ?_, Finset.insert_erase hvw⟩
    rw [mem_PM]
    constructor
    · intro e he
      rw [Finset.mem_erase] at he
      obtain ⟨hene, heF⟩ := he
      have hePS := hF heF
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_PS] at hePS ⊢
        obtain ⟨hab, ha, hb⟩ := hePS
        have T1 := T a b heF hab ha hb
        have T2 := T b a (Sym2.eq_swap ▸ heF) hab.symm hb ha
        have hav : a ≠ v := by
          rintro rfl; apply hene; rw [T1.1 rfl]
        have haw : a ≠ w := by
          rintro rfl; apply hene; rw [T1.2 rfl]; exact Sym2.eq_swap
        have hbv : b ≠ v := by
          rintro rfl; apply hene; rw [T2.1 rfl]; exact Sym2.eq_swap
        have hbw : b ≠ w := by
          rintro rfl; apply hene; rw [T2.2 rfl]
        simp only [Finset.mem_erase]
        exact ⟨hab, ⟨haw, hav, ha⟩, ⟨hbw, hbv, hb⟩⟩
    · intro x hx
      simp only [Finset.mem_erase] at hx
      obtain ⟨hxw, hxv, hxS⟩ := hx
      obtain ⟨y, ⟨hyS, hxy, hxyne⟩, hyu⟩ := hP x hxS
      have T2 := T y x (Sym2.eq_swap ▸ hxy) hxyne.symm hyS hxS
      have hyv : y ≠ v := fun h => hxw (T2.1 h)
      have hyw : y ≠ w := fun h => hxv (T2.2 h)
      refine ⟨y, ⟨?_, ?_, hxyne⟩, ?_⟩
      · simp only [Finset.mem_erase]; exact ⟨hyw, hyv, hyS⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, hxy⟩
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxv h1
        · exact hxw h1
      · rintro y' ⟨hy'S, hxy', hne'⟩
        simp only [Finset.mem_erase] at hy'S
        exact hyu y' ⟨hy'S.2.2, (Finset.mem_erase.1 hxy').2, hne'⟩
  · rintro ⟨w, ⟨hwv, hwS⟩, F', hF', rfl⟩
    rw [mem_PM] at hF' ⊢
    obtain ⟨hF', hP'⟩ := hF'
    have N : ∀ a b, s(a, b) ∈ F' → a ≠ v ∧ a ≠ w ∧ a ∈ S ∧ b ≠ v ∧ b ≠ w ∧ b ∈ S := by
      intro a b hab
      have := hF' hab
      rw [mem_PS] at this
      simp only [Finset.mem_erase] at this
      tauto
    constructor
    · intro e he
      rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · rw [mem_PS]; exact ⟨hwv.symm, hv, hwS⟩
      · exact PS_mono (fun x hx => (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2) (hF' he)
    · intro x hxS
      by_cases hxv : x = v
      · subst hxv
        refine ⟨w, ⟨hwS, Finset.mem_insert_self _ _, hwv.symm⟩, ?_⟩
        rintro y ⟨hyS, hxy, hne⟩
        rw [Finset.mem_insert] at hxy
        rcases hxy with h | h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1.symm hwv
        · exact absurd rfl (N _ _ h).1
      by_cases hxw : x = w
      · subst hxw
        refine ⟨v, ⟨hv, Finset.mem_insert.2 (Or.inl Sym2.eq_swap), hxv⟩, ?_⟩
        rintro y ⟨hyS, hxy, hne⟩
        rw [Finset.mem_insert] at hxy
        rcases hxy with h | h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 hxv
          · exact h2
        · exact absurd rfl (N _ _ h).2.1
      have hx' : x ∈ (S.erase v).erase w := by
        simp only [Finset.mem_erase]; exact ⟨hxw, hxv, hxS⟩
      obtain ⟨y, ⟨hyS, hxy, hxyne⟩, hyu⟩ := hP' x hx'
      refine ⟨y, ⟨(N _ _ hxy).2.2.2.2.2, Finset.mem_insert_of_mem hxy, hxyne⟩, ?_⟩
      rintro y' ⟨hy'S, hxy', hne'⟩
      rw [Finset.mem_insert] at hxy'
      rcases hxy' with h | h
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hxv
        · exact absurd h1 hxw
      · have hN := N _ _ h
        apply hyu y' ⟨?_, h, hne'⟩
        simp only [Finset.mem_erase]
        exact ⟨hN.2.2.2.2.1, hN.2.2.2.1, hN.2.2.2.2.2⟩

lemma count {n : ℕ} : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = 2 * k →
    (PM S).card * (2 ^ k * k.factorial) = (2 * k).factorial ∧ ∀ F ∈ PM S, F.card = k := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (by simpa using hS)
    subst hS0
    have hPS : PS (∅ : Finset (Fin n)) = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b => rw [mem_PS]; simp
    have hPM : PM (∅ : Finset (Fin n)) = {∅} := by
      ext F
      rw [mem_PM, hPS]
      simp [Perf]
    rw [hPM]
    simp
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨v, hv⟩ := hne
    have hcardw : ∀ w ∈ S.erase v, ((S.erase v).erase w).card = 2 * k := by
      intro w hw
      rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hv]; omega
    have hnotin : ∀ w, ∀ F' ∈ PM ((S.erase v).erase w), s(v, w) ∉ F' := by
      intro w F' hF' h
      have := ((mem_PM _ _).1 hF').1 h
      rw [mem_PS] at this
      simp at this
    have hinj : ∀ w, Set.InjOn (insert s(v, w))
        (↑(PM ((S.erase v).erase w)) : Set (Finset (Sym2 (Fin n)))) := by
      intro w F1 h1 F2 h2 h
      have e1 := Finset.erase_insert (hnotin w F1 h1)
      have e2 := Finset.erase_insert (hnotin w F2 h2)
      rw [← e1, ← e2, h]
    constructor
    · rw [decomp S v hv, Finset.card_biUnion]
      · have : ∀ w ∈ S.erase v,
            ((PM ((S.erase v).erase w)).image (insert s(v, w))).card * (2 ^ k * k.factorial)
              = (2 * k).factorial := by
          intro w hw
          rw [Finset.card_image_of_injOn (hinj w)]
          exact (ih _ (hcardw w hw)).1
        have h2 : (∑ w ∈ S.erase v,
            ((PM ((S.erase v).erase w)).image (insert s(v, w))).card) * (2 ^ k * k.factorial)
              = (2 * k + 1) * (2 * k).factorial := by
          rw [Finset.sum_mul, Finset.sum_congr rfl this, Finset.sum_const,
            Finset.card_erase_of_mem hv, hS, smul_eq_mul]
          congr 1
        have e3 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e3, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ, ← h2]
        ring
      · intro w hw w' hw' hww'
        rw [Function.onFun, Finset.disjoint_left]
        intro F h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨F1, hF1, rfl⟩ := h1
        obtain ⟨F2, hF2, h⟩ := h2
        have hmem : s(v, w) ∈ insert s(v, w') F2 := by
          rw [h]; exact Finset.mem_insert_self _ _
        rw [Finset.mem_insert] at hmem
        rcases hmem with h' | h'
        · rw [Sym2.eq_iff] at h'
          rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hww' h2
          · exact (Finset.mem_erase.1 hw').1 h1.symm
        · have := ((mem_PM _ _).1 hF2).1 h'
          rw [mem_PS] at this
          simp at this
    · intro F hF
      rw [decomp S v hv] at hF
      simp only [Finset.mem_biUnion, Finset.mem_image] at hF
      obtain ⟨w, hw, F', hF', rfl⟩ := hF
      rw [Finset.card_insert_of_notMem (hnotin w F' hF'), (ih _ (hcardw w hw)).2 F' hF']

lemma perf_insert {n : ℕ} (S : Finset (Fin n)) (a : Sym2 (Fin n)) (ha : a ∉ PS S)
    (F : Finset (Sym2 (Fin n))) : Perf (insert a F) S ↔ Perf F S := by
  unfold Perf
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro hv
  apply existsUnique_congr
  intro w
  constructor
  · rintro ⟨hw, h, hne⟩
    refine ⟨hw, ?_, hne⟩
    rw [Finset.mem_insert] at h
    rcases h with h | h
    · exfalso; apply ha; rw [← h, mem_PS]; exact ⟨hne, hv, hw⟩
    · exact h
  · rintro ⟨hw, h, hne⟩
    exact ⟨hw, Finset.mem_insert_of_mem h, hne⟩

lemma PS_sub_U {n : ℕ} (S : Finset (Fin n)) : PS S ⊆ U n := by
  intro e he
  simp only [PS, U, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.1

lemma prob_eq {n : ℕ} (k : ℕ) (S : Finset (Fin n)) (hS : S.card = 2 * k) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    erProb n p (fun G => IsPerfectOn G S) =
      ((PM S).card : ℝ) * (p ^ k * (1 - p) ^ (Nat.choose (2 * k) 2 - k)) := by
  rw [erProb_eq p hp0 hp1]
  have hU : U n = (U n \ PS S) ∪ PS S := (Finset.sdiff_union_of_subset (PS_sub_U S)).symm
  rw [hU, sum_reduce p (PS S) (fun F => if IsPerfectOn (gr F) S then (1 : ℝ) else 0) ?_ _
    Finset.sdiff_disjoint]
  · have h1 : ∀ F ∈ (PS S).powerset,
        wt p (PS S) F * (if IsPerfectOn (gr F) S then (1 : ℝ) else 0) =
          if Perf F S then p ^ k * (1 - p) ^ (Nat.choose (2 * k) 2 - k) else 0 := by
      intro F hF
      rw [perf_iff]
      split_ifs with h
      · have hmem : F ∈ PM S := (mem_PM S F).2 ⟨Finset.mem_powerset.1 hF, h⟩
        rw [wt_eq p _ _ (Finset.mem_powerset.1 hF), (count k S hS).2 F hmem, PS_card, hS, mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    change ∑ F ∈ PM S, _ = _
    rw [Finset.sum_const, nsmul_eq_mul]
  · intro a ha F
    simp only [perf_iff, perf_insert S a ha F]

end Eq4Aux

open Eq4Aux in
theorem solution {n : ℕ} (k : ℕ) (S : Finset (Fin n)) (hS : S.card = 2 * k) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    erProb n p (fun G => IsPerfectOn G S) =
      (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
        (1 - p) ^ (Nat.choose (2 * k) 2 - k) * p ^ k := by
  rw [prob_eq k S hS p hp0 hp1]
  have hc := (count k S hS).1
  have hc' : ((PM S).card : ℝ) * ((2 : ℝ) ^ k * (k.factorial : ℝ)) = ((2 * k).factorial : ℝ) := by
    exact_mod_cast hc
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k * (k.factorial : ℝ) := by positivity
  rw [← hc']
  field_simp
