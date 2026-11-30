-- Prove2me | solution 2 for BddExp3SUM.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:56:37.330387+00:00
-- url     : https://prove2.me/submissions/06004c55-139a-4b79-815a-e64b315aaac3

import Definitions.hex_43.hex_67.Def_BddExp3SUM_Blocks
import Theorems.hex_5d.hex_13.Thm_BddExp3SUM_eq_6
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

open BddExp3SUM Finset
open scoped BigOperators

set_option maxHeartbeats 1500000

theorem solution {M r n k q e p : ℕ} [NeZero M] {S U : Fin 3 → Finset (Grp M r)}
    (h : Cert M r n S U k q e p) (u : Fin (k + q) → Grp M r)
    (parts₂ parts₃ : Finset (Finset (Grp M r)))
    (hb₂ : IsBlockCut (piHash h.p_dvd e u) (U 1) (σ M n) parts₂)
    (hb₃ : IsBlockCut (piHash h.p_dvd e u) (U 2) (σ M n) parts₃)
    (z : Finset (Grp M r) → Grp M r) (hz₂ : ∀ b ∈ parts₂, z b ∈ b) (hz₃ : ∀ b ∈ parts₃, z b ∈ b) :
    let K := KHash e u
    let Pr := probes (piHash h.p_dvd e u) (U 0) parts₂ parts₃ z
    let A := B M r e k q p
    let A₁ := B₁ M r e k q p
    let A₂ := B₂ M r e k q p
    (∀ b ∈ parts₂ ∪ parts₃, ∀ x ∈ b, K x - K (z b) ∈ A) ∧
    (∀ Q ∈ Pr, wProbe K z Q ∈ A ∧
      ∃! v : A₁ × A₂, (v.1 : KTarget M r e k q) + v.2 = wProbe K z Q) ∧
    (∀ Q ∈ Pr, ∀ (μ₁ : A₁) (μ₂ : A₂), (μ₁ : KTarget M r e k q) + μ₂ = wProbe K z Q →
      (0 < supportEntry K z A₁ A₂ A (Q.2.1, μ₁) (Q.2.2, μ₂) ↔
        ∃ x₂ ∈ Q.2.1, ∃ x₃ ∈ Q.2.2, K (Q.1 + x₂ + x₃) = 0)) ∧
    (∀ x₁ ∈ U 0, ∀ x₂ ∈ U 1, ∀ x₃ ∈ U 2, x₁ + x₂ + x₃ = 0 →
      ∃ b₂ ∈ parts₂, ∃ b₃ ∈ parts₃, x₂ ∈ b₂ ∧ x₃ ∈ b₃ ∧ (x₁, b₂, b₃) ∈ Pr ∧
        IsPositiveProbe K z A₁ A₂ A (x₁, b₂, b₃)) ∧
    ∀ Qs : Finset (Grp M r × Finset (Grp M r) × Finset (Grp M r)),
      (∀ Q ∈ Qs, Q ∈ Pr ∧ IsPositiveProbe K z A₁ A₂ A Q ∧
        ¬ ∃ x₂ ∈ Q.2.1, ∃ x₃ ∈ Q.2.2, Q.1 + x₂ + x₃ = 0) →
        Qs.card ≤ countFalse U K := by
  classical
  dsimp only
  have canonicalFilter {X : Type} (xs : Finset X) (P : X → Prop) (d : DecidablePred P) :
      @Finset.filter X P d xs = @Finset.filter X P (fun x => Classical.propDecidable (P x)) xs :=
    @Finset.filter_congr_decidable X xs P d (fun x => Classical.propDecidable (P x))
  let K := KHash e u
  let φ := piHash h.p_dvd e u
  let Pr := probes φ (U 0) parts₂ parts₃ z
  let T := KTarget M r e k q
  let A := B M r e k q p
  let A₁ := B₁ M r e k q p
  let A₂ := B₂ M r e k q p
  let Probe := Grp M r × Finset (Grp M r) × Finset (Grp M r)
  have eqSix := BddExp3SUM.eq_6 (e := e) h.p_prime h.p_dvd u
  have hlabel (b : Finset (Grp M r)) (hb : b ∈ parts₂ ∪ parts₃) (x : Grp M r) (hx : x ∈ b) :
      φ x = φ (z b) := by
    rcases mem_union.mp hb with h₂ | h₃
    · exact hb₂.same_label b h₂ x hx (z b) (hz₂ b h₂)
    · exact hb₃.same_label b h₃ x hx (z b) (hz₃ b h₃)
  have hdiff (b : Finset (Grp M r)) (hb : b ∈ parts₂ ∪ parts₃) (x : Grp M r) (hx : x ∈ b) :
      K x - K (z b) ∈ A := by
    have hp₀ : φ (x - z b) = 0 := by rw [map_sub, hlabel b hb x hx, sub_self]
    simpa only [map_sub] using eqSix.1 (x - z b) hp₀
  have hmem (Q : Probe) (hQ : Q ∈ Pr) :
      (Q.1 ∈ U 0 ∧ Q.2.1 ∈ parts₂ ∧ Q.2.2 ∈ parts₃) ∧
      φ Q.1 + φ (z Q.2.1) + φ (z Q.2.2) = 0 := by
    rcases Q with ⟨x,s₂,s₃⟩
    simp only [Pr, probes, mem_filter] at hQ
    obtain ⟨hx,h23⟩ := Finset.mem_product.mp hQ.1
    obtain ⟨h₂,h₃⟩ := Finset.mem_product.mp h23
    exact ⟨⟨hx,h₂,h₃⟩,hQ.2⟩
  have hsplit (Q : Probe) (hQ : Q ∈ Pr) :
      wProbe K z Q ∈ A ∧ ∃! v : A₁ × A₂, (v.1 : T) + v.2 = wProbe K z Q := by
    have hp₀ : φ (Q.1 + z Q.2.1 + z Q.2.2) = 0 := by
      simpa only [map_add] using (hmem Q hQ).2
    have hm : wProbe K z Q ∈ A := by
      simpa only [wProbe, map_add] using eqSix.1 (Q.1 + z Q.2.1 + z Q.2.2) hp₀
    exact ⟨hm, eqSix.2.2.2.2.2 (wProbe K z Q) hm⟩
  have htest (Q : Probe) (hQ : Q ∈ Pr) (μ₁ : A₁) (μ₂ : A₂)
      (hμ : (μ₁ : T) + μ₂ = wProbe K z Q) :
      (0 < supportEntry K z A₁ A₂ A (Q.2.1, μ₁) (Q.2.2, μ₂)) ↔
        ∃ x₂ ∈ Q.2.1, ∃ x₃ ∈ Q.2.2, K (Q.1 + x₂ + x₃) = 0 := by
    let _ : Fintype A := Fintype.ofFinite A
    let term : A → ℤ := fun a => supportX K z A₁ A (Q.2.1, μ₁) a *
      supportY K z A₂ A a (Q.2.2, μ₂)
    have hnonneg (a : A) : 0 ≤ term a := by
      apply mul_nonneg <;> simp only [supportX, supportY] <;> split_ifs <;> decide
    have he : supportEntry K z A₁ A₂ A (Q.2.1, μ₁) (Q.2.2, μ₂) = ∑ a : A, term a := by
      exact finsum_eq_sum_of_fintype _
    rw [he]
    constructor
    · intro hpos
      have hsome : ∃ a : A, 0 < term a := by
        by_contra! hnone
        have hle := sum_nonpos (fun a (_ : a ∈ (univ : Finset A)) => hnone a)
        exact (not_le_of_gt hpos) (by simpa using hle)
      obtain ⟨a,ha⟩ := hsome
      have hx : ∃ x₂ ∈ Q.2.1, K x₂ - K (z Q.2.1) + (μ₁ : T) = a := by
        by_contra hn
        have hz : supportX K z A₁ A (Q.2.1, μ₁) a = 0 := by simp [supportX, hn]
        simp [term, hz] at ha
      have hy : ∃ x₃ ∈ Q.2.2, -(K x₃ - K (z Q.2.2)) - (μ₂ : T) = a := by
        by_contra hn
        have hz : supportY K z A₂ A a (Q.2.2, μ₂) = 0 := by
          simp only [supportY, if_neg hn]
        simp [term, hz] at ha
      obtain ⟨x₂, hx₂, hx₂eq⟩ := hx
      obtain ⟨x₃, hx₃, hx₃eq⟩ := hy
      refine ⟨x₂,hx₂,x₃,hx₃,?_⟩
      rw [map_add, map_add]
      change (μ₁ : T) + μ₂ = K Q.1 + K (z Q.2.1) + K (z Q.2.2) at hμ
      calc
        K Q.1 + K x₂ + K x₃ =
          (K x₂ - K (z Q.2.1) + (μ₁ : T)) - (-(K x₃ - K (z Q.2.2)) - (μ₂ : T)) +
            ((K Q.1 + K (z Q.2.1) + K (z Q.2.2)) - ((μ₁ : T) + μ₂)) := by abel
        _ = 0 := by rw [hx₂eq,hx₃eq,hμ,sub_self,sub_self,add_zero]
    · rintro ⟨x₂, hx₂, x₃, hx₃, hs⟩
      have hblock := (hmem Q hQ).1.2.1
      have hm : (μ₁ : T) ∈ A := μ₁.property.1
      let a : A := ⟨K x₂ - K (z Q.2.1) + μ₁,
        A.add_mem (hdiff Q.2.1 (mem_union_left _ hblock) x₂ hx₂) hm⟩
      have hx₂eq : K x₂ - K (z Q.2.1) + (μ₁ : T) = a := rfl
      have hx₃eq : -(K x₃ - K (z Q.2.2)) - (μ₂ : T) = a := by
        rw [map_add, map_add] at hs
        change (μ₁ : T) + μ₂ = K Q.1 + K (z Q.2.1) + K (z Q.2.2) at hμ
        change -(K x₃ - K (z Q.2.2)) - (μ₂ : T) = K x₂ - K (z Q.2.1) + μ₁
        calc
          -(K x₃ - K (z Q.2.2)) - (μ₂ : T) =
            K x₂ - K (z Q.2.1) + (μ₁ : T) +
              ((K Q.1 + K (z Q.2.1) + K (z Q.2.2)) - ((μ₁ : T) + μ₂)) -
              (K Q.1 + K x₂ + K x₃) := by abel
          _ = _ := by rw [hμ,hs,sub_self,add_zero,sub_zero]
      have hterm : term a = 1 := by
        have hx : ∃ w ∈ Q.2.1, K w - K (z Q.2.1) + (μ₁ : T) = a := ⟨x₂,hx₂,hx₂eq⟩
        have hy : ∃ w ∈ Q.2.2, -(K w - K (z Q.2.2)) - (μ₂ : T) = a := ⟨x₃,hx₃,hx₃eq⟩
        simp only [term, supportX, supportY, if_pos hx, if_pos hy, mul_one]
      have hl := single_le_sum (fun i (_ : i ∈ (univ : Finset A)) => hnonneg i) (mem_univ a)
      rw [hterm] at hl
      exact zero_lt_one.trans_le hl
  refine ⟨hdiff, hsplit, htest, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ he
    obtain ⟨b₂, hb₂', hxb₂⟩ := hb₂.cover x₂ hx₂
    obtain ⟨b₃, hb₃', hxb₃⟩ := hb₃.cover x₃ hx₃
    let Q : Probe := (x₁,b₂,b₃)
    have hQ : Q ∈ Pr := by
      simp only [Pr, probes, Q, mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨hx₁, Finset.mem_product.mpr ⟨hb₂',hb₃'⟩⟩,?_⟩
      rw [← hlabel b₂ (mem_union_left _ hb₂') x₂ hxb₂,
        ← hlabel b₃ (mem_union_right _ hb₃') x₃ hxb₃, ← map_add, ← map_add, he, map_zero]
    obtain ⟨v, hv, _⟩ := (hsplit Q hQ).2
    have hK : K (x₁ + x₂ + x₃) = 0 := by rw [he, map_zero]
    exact ⟨b₂,hb₂',b₃,hb₃',hxb₂,hxb₃,hQ,v.1,v.2,hv,(htest Q hQ v.1 v.2 hv).2 ⟨x₂,hxb₂,x₃,hxb₃,hK⟩⟩
  · intro Qs hs
    have hselect (Q : Qs) : ∃ x₂ ∈ Q.val.2.1, ∃ x₃ ∈ Q.val.2.2, K (Q.val.1 + x₂ + x₃) = 0 := by
      obtain ⟨hQ, ⟨μ₁,μ₂,hμ,hpos⟩, _⟩ := hs Q Q.property
      exact (htest Q hQ μ₁ μ₂ hμ).1 hpos
    choose pick₂ hpick₂ pick₃ hpick₃ hpicks using hselect
    let target := (U 0 ×ˢ U 1 ×ˢ U 2).filter fun Q => Q.1 + Q.2.1 + Q.2.2 ≠ 0 ∧
      K (Q.1 + Q.2.1 + Q.2.2) = 0
    let f (Q : Qs) := (Q.val.1, pick₂ Q, pick₃ Q)
    have hf (Q : Qs) : f Q ∈ target := by
      obtain ⟨hQ, _, hfalse⟩ := hs Q Q.property
      obtain ⟨h₁,h₂,h₃⟩ := (hmem Q hQ).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁, mem_product.mpr
        ⟨hb₂.subset _ h₂ (hpick₂ Q), hb₃.subset _ h₃ (hpick₃ Q)⟩⟩,
        fun hzero => hfalse ⟨pick₂ Q,hpick₂ Q,pick₃ Q,hpick₃ Q,hzero⟩, hpicks Q⟩
    have hinj : Function.Injective f := by
      intro a b he
      have hma := (hmem a (hs a a.property).1).1
      have hmb := (hmem b (hs b b.property).1).1
      change (a.val.1,pick₂ a,pick₃ a) = (b.val.1,pick₂ b,pick₃ b) at he
      have h₁ : a.val.1 = b.val.1 := congrArg (fun x : Grp M r × Grp M r × Grp M r => x.1) he
      have h₂ : pick₂ a = pick₂ b := congrArg (fun x : Grp M r × Grp M r × Grp M r => x.2.1) he
      have h₃ : pick₃ a = pick₃ b := congrArg (fun x : Grp M r × Grp M r × Grp M r => x.2.2) he
      have hb₂' : a.val.2.1 = b.val.2.1 := by
        by_contra hn
        have hd := hb₂.disjoint _ hma.2.1 _ hmb.2.1 hn
        exact (Finset.disjoint_left.mp hd (hpick₂ a)) (h₂ ▸ hpick₂ b)
      have hb₃' : a.val.2.2 = b.val.2.2 := by
        by_contra hn
        have hd := hb₃.disjoint _ hma.2.2 _ hmb.2.2 hn
        exact (Finset.disjoint_left.mp hd (hpick₃ a)) (h₃ ▸ hpick₃ b)
      exact Subtype.ext (Prod.ext h₁ (Prod.ext hb₂' hb₃'))
    have hc : Qs.card ≤ target.card := by
      simpa only [card_attach] using card_le_card_of_injOn (s := Qs.attach) (t := target)
        f (fun x _ => hf x) hinj.injOn
    simpa only [target,countFalse,canonicalFilter] using hc




