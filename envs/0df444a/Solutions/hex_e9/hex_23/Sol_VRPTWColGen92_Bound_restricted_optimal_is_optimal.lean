-- Prove2me | solution 1 for VRPTWColGen92.Bound.restricted_optimal_is_optimal
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T12:52:09.76915+00:00
-- url     : https://prove2.me/submissions/f8673dc6-580d-4a9a-8813-7a085a4c1607

import Mathlib
import Definitions.hex_42.hex_fb.Def_VRPTWColGen92_Bound_Network
import Definitions.hex_f9.hex_87.Def_VRPTWColGen92_Bound_CoveringLP
set_option autoImplicit false
namespace VRPTWColGen92.Bound

section Cone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def ConeS (v : ι → (κ → ℝ)) (s : Finset ι) : Set (κ → ℝ) :=
  {x | ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, i ∉ s → a i = 0) ∧ x = ∑ i, a i • v i}

lemma isCompact_N (s : Finset ι) (R : ℝ) :
    IsCompact {a : ι → ℝ | (∀ i, 0 ≤ a i) ∧ (∀ i, i ∉ s → a i = 0) ∧ ∑ i, a i ≤ R} := by
  have hc : IsCompact (Set.pi Set.univ (fun _ : ι => Set.Icc (0:ℝ) R)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hc.of_isClosed_subset ?_ ?_
  · have h1 : {a : ι → ℝ | (∀ i, 0 ≤ a i) ∧ (∀ i, i ∉ s → a i = 0) ∧ ∑ i, a i ≤ R}
        = (⋂ i, {a : ι → ℝ | 0 ≤ a i}) ∩ (⋂ i ∈ (sᶜ : Set ι), {a : ι → ℝ | a i = 0}) ∩
          {a : ι → ℝ | ∑ i, a i ≤ R} := by
      ext a; simp [Set.mem_iInter, and_assoc]
    rw [h1]
    refine (IsClosed.inter (IsClosed.inter ?_ ?_) ?_)
    · exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    · exact isClosed_iInter (fun i => isClosed_iInter (fun _ => isClosed_eq (continuous_apply i) continuous_const))
    · exact isClosed_le (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const
  · rintro a ⟨h0, h1, h2⟩
    intro i _
    refine ⟨h0 i, ?_⟩
    calc a i ≤ ∑ j, a j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
      _ ≤ R := h2

lemma contA (v : ι → (κ → ℝ)) : Continuous (fun a : ι → ℝ => ∑ i, a i • v i) := by
  refine continuous_finset_sum _ (fun i _ => ?_)
  exact (continuous_apply i).smul continuous_const

lemma cone_closed (v : ι → (κ → ℝ)) :
    ∀ n : ℕ, ∀ s : Finset ι, s.card = n → IsClosed (ConeS v s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs
  by_cases h : ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∀ i, i ∉ s → l i = 0) ∧ (∃ j, 0 < l j) ∧
      ∑ i, l i • v i = 0
  · obtain ⟨l, hl0, hls, ⟨j0, hj0⟩, hl⟩ := h
    have hU : ConeS v s = ⋃ j ∈ s, ConeS v (s.erase j) := by
      ext x
      constructor
      · rintro ⟨a, ha0, has, rfl⟩
        have hne : (Finset.univ.filter (fun i => 0 < l i)).Nonempty := ⟨j0, by simp [hj0]⟩
        obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun i => a i / l i) hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
        have hjs : j ∈ s := by
          by_contra hc; have := hls j hc; linarith
        simp only [Set.mem_iUnion]
        refine ⟨j, hjs, fun i => a i - (a j / l j) * l i, ?_, ?_, ?_⟩
        · intro i
          by_cases hi : 0 < l i
          · have := hmin i hi
            rw [div_le_div_iff₀ hj hi] at this
            have : a j * l i ≤ a i * l j := this
            have h3 : (a j / l j) * l i ≤ a i := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hj]; linarith
            linarith
          · have : l i = 0 := le_antisymm (not_lt.mp hi) (hl0 i)
            simp [this, ha0 i]
        · intro i hi
          by_cases hij : i = j
          · subst hij; simp [div_mul_cancel₀ _ hj.ne']
          · have : i ∉ s := by
              intro hh; exact hi (Finset.mem_erase.mpr ⟨hij, hh⟩)
            simp [has i this, hls i this]
        · have : ∑ i, (a i - (a j / l j) * l i) • v i
              = ∑ i, a i • v i - (a j / l j) • ∑ i, l i • v i := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [sub_smul, smul_smul]
          rw [this, hl]; simp
      · intro hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨j, hj, a, ha0, has, rfl⟩ := hx
        refine ⟨a, ha0, fun i hi => has i (fun h' => hi (Finset.mem_of_mem_erase h')), rfl⟩
    rw [hU]
    refine isClosed_biUnion_finset (fun j hj => ?_)
    exact ih (s.erase j).card (by rw [← hs]; exact Finset.card_erase_lt_of_mem hj) _ rfl
  · push_neg at h
    -- no positive dependence
    have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → (∀ i, i ∉ s → a i = 0) →
        δ * ∑ i, a i ≤ ‖∑ i, a i • v i‖ := by
      by_cases hK : ({a : ι → ℝ | (∀ i, 0 ≤ a i) ∧ (∀ i, i ∉ s → a i = 0) ∧ ∑ i, a i ≤ 1} ∩
          {a | ∑ i, a i = 1}).Nonempty
      · have hKc : IsCompact ({a : ι → ℝ | (∀ i, 0 ≤ a i) ∧ (∀ i, i ∉ s → a i = 0) ∧ ∑ i, a i ≤ 1} ∩
          {a | ∑ i, a i = 1}) :=
          (isCompact_N s 1).inter_right
            (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)
        obtain ⟨a0, ha0, hmin⟩ := hKc.exists_isMinOn hK
          ((contA v).norm.continuousOn)
        obtain ⟨⟨h0, h1, _⟩, h2⟩ := ha0
        have hpos : 0 < ‖∑ i, a0 i • v i‖ := by
          rw [norm_pos_iff]
          intro hz
          have hex : ∃ j, 0 < a0 j := by
            by_contra hc
            push_neg at hc
            have : ∑ i, a0 i = 0 := Finset.sum_eq_zero (fun i _ => le_antisymm (hc i) (h0 i))
            simp at h2; linarith
          have := h a0 h0 h1 hex
          exact this hz
        refine ⟨‖∑ i, a0 i • v i‖, hpos, fun a ha0' has' => ?_⟩
        rcases (Finset.sum_nonneg (fun i _ => ha0' i)).eq_or_lt with hz | hz
        · rw [← hz]; simp
        · set σ := ∑ i, a i with hσ
          have hmem : (fun i => a i / σ) ∈ ({a : ι → ℝ | (∀ i, 0 ≤ a i) ∧ (∀ i, i ∉ s → a i = 0) ∧ ∑ i, a i ≤ 1} ∩
              {a | ∑ i, a i = 1}) := by
            have hs1 : ∑ i, a i / σ = 1 := by
              rw [← Finset.sum_div]; exact div_self hz.ne'
            refine ⟨⟨fun i => div_nonneg (ha0' i) hz.le, fun i hi => by simp [has' i hi], hs1.le⟩, hs1⟩
          have := hmin hmem
          simp only [Set.mem_setOf_eq] at this
          have e : ∑ i, (a i / σ) • v i = σ⁻¹ • ∑ i, a i • v i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [smul_smul, div_eq_inv_mul]
          rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz)] at this
          have h3 := mul_le_mul_of_nonneg_left this hz.le
          rw [← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul] at h3
          linarith
      · refine ⟨1, one_pos, fun a ha0' has' => ?_⟩
        rcases (Finset.sum_nonneg (fun i _ => ha0' i)).eq_or_lt with hz | hz
        · rw [← hz]; simp
        · exfalso
          apply hK
          set σ := ∑ i, a i
          have hs1 : ∑ i, a i / σ = 1 := by
            rw [← Finset.sum_div]; exact div_self hz.ne'
          exact ⟨fun i => a i / σ, ⟨fun i => div_nonneg (ha0' i) hz.le, fun i hi => by simp [has' i hi], hs1.le⟩, hs1⟩
    obtain ⟨δ, hδ0, hδ⟩ := hδ
    rw [← closure_subset_iff_isClosed]
    intro x hx
    rw [mem_closure_iff_seq_limit] at hx
    obtain ⟨u, hu, hlim⟩ := hx
    have hev : ∀ᶠ k in Filter.atTop, u k ∈ (fun a : ι → ℝ => ∑ i, a i • v i) ''
        {a : ι → ℝ | (∀ i, 0 ≤ a i) ∧ (∀ i, i ∉ s → a i = 0) ∧ ∑ i, a i ≤ (‖x‖ + 1) / δ} := by
      have : ∀ᶠ k in Filter.atTop, ‖u k‖ < ‖x‖ + 1 := by
        have := (hlim.norm).eventually (gt_mem_nhds (show ‖x‖ < ‖x‖ + 1 by linarith))
        exact this
      filter_upwards [this] with k hk
      obtain ⟨a, ha0, has, hk'⟩ := hu k
      refine ⟨a, ⟨ha0, has, ?_⟩, hk'.symm⟩
      have := hδ a ha0 has
      rw [← hk'] at this
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hT : IsCompact ((fun a : ι → ℝ => ∑ i, a i • v i) ''
        {a : ι → ℝ | (∀ i, 0 ≤ a i) ∧ (∀ i, i ∉ s → a i = 0) ∧ ∑ i, a i ≤ (‖x‖ + 1) / δ}) :=
      (isCompact_N s _).image (contA v)
    have hxT := hT.isClosed.mem_of_tendsto hlim hev
    obtain ⟨a, ⟨ha0, has, _⟩, hax⟩ := hxT
    exact ⟨a, ha0, has, hax.symm⟩

lemma cone_convex (v : ι → (κ → ℝ)) (s : Finset ι) : Convex ℝ (ConeS v s) := by
  rintro x ⟨a, ha0, has, rfl⟩ y ⟨b, hb0, hbs, rfl⟩ p q hp hq _
  refine ⟨fun i => p * a i + q * b i, fun i => by have := ha0 i; have := hb0 i; positivity,
    fun i hi => by simp [has i hi, hbs i hi], ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_smul, smul_smul, smul_smul]

lemma farkas (v : ι → (κ → ℝ)) (b : κ → ℝ) :
    (∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ b = ∑ i, a i • v i) ∨
    (∃ φ : κ → ℝ, (∀ i, 0 ≤ ∑ k, φ k * v i k) ∧ ∑ k, φ k * b k < 0) := by
  by_cases hb : b ∈ ConeS v Finset.univ
  · obtain ⟨a, ha0, _, hab⟩ := hb
    exact Or.inl ⟨a, ha0, hab⟩
  · right
    obtain ⟨f, u, hfb, hfs⟩ := geometric_hahn_banach_point_closed (cone_convex v Finset.univ)
      (cone_closed v _ Finset.univ rfl) hb
    have h0 : (0 : κ → ℝ) ∈ ConeS v Finset.univ :=
      ⟨0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
    have hu : u < 0 := by simpa using hfs 0 h0
    have hgen : ∀ i, 0 ≤ f (v i) := by
      intro i
      by_contra hc
      push_neg at hc
      have hmem : (u / f (v i)) • v i ∈ ConeS v Finset.univ := by
        refine ⟨Pi.single i (u / f (v i)), fun j => ?_, fun _ h => absurd (Finset.mem_univ _) h, ?_⟩
        · by_cases hj : j = i
          · subst hj; simp only [Pi.single_eq_same]; exact div_nonneg_of_nonpos hu.le hc.le
          · simp [hj]
        · simp [Pi.single_apply]
      have := hfs _ hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hc.ne] at this
      exact lt_irrefl _ this
    have key : ∀ w : κ → ℝ, f w = ∑ k, f (Pi.single k 1) * w k := by
      intro w
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have : (Pi.single k (w k) : κ → ℝ) = w k • (Pi.single k (1:ℝ) : κ → ℝ) := by
        ext j; by_cases hj : j = k <;> simp [hj, Pi.single_apply]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    refine ⟨fun k => f (Pi.single k 1), fun i => ?_, ?_⟩
    · have := hgen i
      rw [key (v i)] at this
      exact this
    · have := key b
      show ∑ k, f (Pi.single k 1) * b k < 0
      rw [← this]; linarith
end Cone

section LP
variable {n : ℕ}

lemma sum_supp {α : Type} (x : α →₀ ℝ) (S : Finset α) (hS : x.support ⊆ S) (G : α → ℝ) :
    ∑ p ∈ x.support, G p * x p = ∑ p ∈ S, G p * x p :=
  Finset.sum_subset hS (fun p _ hp => by simp [Finsupp.notMem_support_iff.mp hp])

lemma weak_dual (I : Instance n) (y : DualPoint n) (hπ : ∀ i : Fin (n + 1), i ≠ 0 → 0 ≤ y.π i)
    (hd : 0 ≤ y.πd) (hc : 0 ≤ y.πc)
    (hprice : ∀ p, IsPath3 I p → 0 ≤ columnMarginal I y p) (z' : LPPoint n)
    (hz' : LPFeasible I {p | IsPath3 I p} z') : dualObjective y ≤ objective I z' := by
  obtain ⟨hsup, hnn, hcov, hXd, hXc, hXd0, hXc0⟩ := hz'
  set S := z'.x.support with hS
  have h1 : ∀ p ∈ S, (∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), y.π i * (p.count i : ℝ)) * z'.x p
      + y.πd * z'.x p + y.πc * (cost I p * z'.x p) ≤ cost I p * z'.x p := by
    intro p hp
    have h := hprice p (hsup p hp)
    unfold columnMarginal at h
    have := mul_nonneg h (hnn p)
    nlinarith [this]
  have hsum := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have e1 : ∑ p ∈ S, (∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), y.π i * (p.count i : ℝ)) * z'.x p
      = ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), y.π i * ∑ p ∈ S, (p.count i : ℝ) * z'.x p := by
    calc _ = ∑ p ∈ S, ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)),
          y.π i * ((p.count i : ℝ) * z'.x p) := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), ∑ p ∈ S,
          y.π i * ((p.count i : ℝ) * z'.x p) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  have e2 : dualObjective y ≤
      ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), y.π i * ∑ p ∈ S, (p.count i : ℝ) * z'.x p := by
    unfold dualObjective
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have := hcov i hi0
    have := hπ i hi0
    nlinarith
  have e3 := mul_nonneg hd hXd0
  have e4 := mul_nonneg hc hXc0
  unfold objective
  rw [hXd] at hsum
  rw [hXc] at hsum
  have : ∑ p ∈ S, cost I p * z'.x p = z'.Xc := hXc
  rw [this]
  nlinarith [e1, e2, e3, e4, hsum]

lemma sumC {n : ℕ} (F : Fin (n + 1) → ℝ) :
    ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), F i
      = ∑ i : {i : Fin (n + 1) // i ≠ 0}, F i.1 :=
  Finset.sum_subtype _ (by simp) F

lemma strong_dual (I : Instance n) (R₀ : Finset (List (Fin (n + 1)))) (z : LPPoint n)
    (hz : LPOptimal I (↑R₀ : Set (List (Fin (n + 1)))) z) :
    ∃ y' : DualPoint n, DualFeasible I R₀ y' ∧ objective I z ≤ dualObjective y' := by
  set m := objective I z with hm
  let P := {p // p ∈ R₀}
  let C := {i : Fin (n + 1) // i ≠ 0}
  let v : ((C ⊕ Bool) ⊕ Option P) → (Option P → ℝ) :=
    Sum.elim (Sum.elim
      (fun i r => match r with | none => -1 | some p => ((p.1.count i.1 : ℕ) : ℝ))
      (fun bb r => match r with
        | none => 0
        | some p => if bb then 1 else cost I p.1))
      (fun o r => if r = o then 1 else 0)
  let b : Option P → ℝ := fun r => match r with | none => -m | some p => cost I p.1
  rcases farkas v b with ⟨a, ha0, hab⟩ | ⟨φ, hφ, hφb⟩
  · -- dual solution
    have hc : ∀ r, b r = ∑ i, a i * v i r := by
      intro r
      have := congrFun hab r
      simpa [Finset.sum_apply] using this
    let π' : Fin (n + 1) → ℝ := fun i => if h : i = 0 then 0 else a (Sum.inl (Sum.inl ⟨i, h⟩))
    have hπ' : ∀ i : C, π' i.1 = a (Sum.inl (Sum.inl i)) := by
      intro i; simp [π', i.2]
    have hnone := hc none
    have hnone' : -m = -(∑ i : C, a (Sum.inl (Sum.inl i))) + a (Sum.inr none) := by
      simpa [v, b, Fintype.sum_sum_type, Fintype.sum_option] using hnone
    refine ⟨⟨π', a (Sum.inl (Sum.inr true)), a (Sum.inl (Sum.inr false))⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [π', dif_neg hi]; exact ha0 _
    · exact ha0 _
    · exact ha0 _
    · intro p hp
      have h := hc (some ⟨p, hp⟩)
      simp [v, b, Fintype.sum_sum_type, Fintype.sum_option, Finset.sum_ite_eq] at h
      have hs := ha0 (Sum.inr (some ⟨p, hp⟩))
      rw [sumC (fun i => π' i * (p.count i : ℝ))]
      simp only [hπ']
      have e : ∑ i : C, a (Sum.inl (Sum.inl i)) * (p.count i.1 : ℝ)
          = ∑ i : C, (p.count i.1 : ℝ) * a (Sum.inl (Sum.inl i)) :=
        Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      show ∑ i : C, a (Sum.inl (Sum.inl i)) * (p.count i.1 : ℝ) + a (Sum.inl (Sum.inr true))
        + a (Sum.inl (Sum.inr false)) * cost I p ≤ cost I p
      nlinarith [h, hs, e]
    · have : dualObjective ⟨π', a (Sum.inl (Sum.inr true)), a (Sum.inl (Sum.inr false))⟩
          = ∑ i : C, a (Sum.inl (Sum.inl i)) := by
        unfold dualObjective
        rw [sumC (fun i => π' i)]
        exact Finset.sum_congr rfl (fun i _ => hπ' i)
      rw [this]
      have := ha0 (Sum.inr none)
      linarith
  · exfalso
    set τ := φ none with hτ
    have hτ0 : 0 ≤ τ := by simpa [v] using hφ (Sum.inr none)
    have hcp : ∀ q : P, 0 ≤ φ (some q) := by
      intro q; simpa [v, Finset.sum_ite_eq] using hφ (Sum.inr (some q))
    have hcov : ∀ i : C, τ ≤ ∑ p : P, φ (some p) * (p.1.count i.1 : ℝ) := by
      intro i
      have := hφ (Sum.inl (Sum.inl i))
      simp [v, Fintype.sum_option, Finset.sum_ite_eq] at this
      linarith
    have hcost : 0 ≤ ∑ p : P, φ (some p) * cost I p.1 := by
      have := hφ (Sum.inl (Sum.inr false))
      simpa [v, Fintype.sum_option] using this
    have hb : ∑ p : P, φ (some p) * cost I p.1 < τ * m := by
      simp [v, b, Fintype.sum_option] at hφb
      linarith
    rcases hτ0.eq_or_lt with h0 | hpos
    · rw [← h0] at hb; linarith
    · let xf : List (Fin (n + 1)) → ℝ := fun p => if h : p ∈ R₀ then φ (some ⟨p, h⟩) / τ else 0
      let x'' : List (Fin (n + 1)) →₀ ℝ :=
        Finsupp.onFinset R₀ xf (fun p hp => by
          by_contra hn; exact hp (by simp [xf, hn]))
      have hx'' : ∀ p : P, x'' p.1 = φ (some p) / τ := by
        intro p; simp [x'', xf, p.2]
      have hsupp : x''.support ⊆ R₀ := Finsupp.support_onFinset_subset
      have hsumP : ∀ G : List (Fin (n + 1)) → ℝ,
          ∑ p ∈ x''.support, G p * x'' p = τ⁻¹ * ∑ p : P, φ (some p) * G p.1 := by
        intro G
        rw [sum_supp x'' R₀ hsupp G, ← Finset.sum_coe_sort R₀, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [hx'']; field_simp
      have hnn'' : ∀ p, 0 ≤ x'' p := by
        intro p
        by_cases hp : p ∈ R₀
        · have := hx'' ⟨p, hp⟩
          simp only at this
          rw [this]; exact div_nonneg (hcp _) hpos.le
        · have : x'' p = 0 := by simp [x'', xf, hp]
          rw [this]
      let Z : LPPoint n := ⟨x'', ∑ p ∈ x''.support, x'' p, ∑ p ∈ x''.support, cost I p * x'' p⟩
      have hZ : LPFeasible I (↑R₀ : Set (List (Fin (n + 1)))) Z := by
        refine ⟨fun p hp => hsupp hp, hnn'', ?_, rfl, rfl, ?_, ?_⟩
        · intro i hi
          have := hsumP (fun p => (p.count i : ℝ))
          show 1 ≤ ∑ p ∈ x''.support, (p.count i : ℝ) * x'' p
          rw [this]
          have h2 := hcov ⟨i, hi⟩
          have : 1 ≤ τ⁻¹ * τ := by rw [inv_mul_cancel₀ hpos.ne']
          calc (1:ℝ) = τ⁻¹ * τ := (inv_mul_cancel₀ hpos.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
        · exact Finset.sum_nonneg (fun p _ => hnn'' p)
        · show 0 ≤ ∑ p ∈ x''.support, cost I p * x'' p
          rw [hsumP]; exact mul_nonneg (inv_nonneg.mpr hpos.le) hcost
      have hle := hz.2 Z hZ
      have : objective I Z = τ⁻¹ * ∑ p : P, φ (some p) * cost I p.1 := hsumP (fun p => cost I p)
      rw [this] at hle
      have h3 : τ⁻¹ * ∑ p : P, φ (some p) * cost I p.1 < τ⁻¹ * (τ * m) :=
        mul_lt_mul_of_pos_left hb (inv_pos.mpr hpos)
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h3
      linarith

end LP

theorem main {n : ℕ} (I : Instance n)
    (R₀ : Finset (List (Fin (n + 1)))) (hR₀ : ∀ p ∈ R₀, IsPath3 I p)
    (z : LPPoint n) (hz : LPOptimal I (↑R₀ : Set (List (Fin (n + 1)))) z)
    (y : DualPoint n) (hy : DualOptimal I R₀ y)
    (hprice : ∀ p, IsPath3 I p → 0 ≤ columnMarginal I y p) :
    LPOptimal I {p | IsPath3 I p} z := by
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨⟨fun p hp => hR₀ p (hz.1.1 p hp), hz.1.2⟩, fun z' hz' => ?_⟩
  obtain ⟨y', hy', hle⟩ := strong_dual I R₀ z hz
  have h1 := hy2 y' hy'
  have h2 := weak_dual I y hy1.1 hy1.2.1 hy1.2.2.1 hprice z' hz'
  linarith

end VRPTWColGen92.Bound

theorem solution {n : ℕ} (I : VRPTWColGen92.Bound.Instance n)
    (R₀ : Finset (List (Fin (n + 1)))) (hR₀ : ∀ p ∈ R₀, VRPTWColGen92.Bound.IsPath3 I p)
    (z : VRPTWColGen92.Bound.LPPoint n)
    (hz : VRPTWColGen92.Bound.LPOptimal I (↑R₀ : Set (List (Fin (n + 1)))) z)
    (y : VRPTWColGen92.Bound.DualPoint n) (hy : VRPTWColGen92.Bound.DualOptimal I R₀ y)
    (hprice : ∀ p, VRPTWColGen92.Bound.IsPath3 I p → 0 ≤ VRPTWColGen92.Bound.columnMarginal I y p) :
    VRPTWColGen92.Bound.LPOptimal I {p | VRPTWColGen92.Bound.IsPath3 I p} z :=
  VRPTWColGen92.Bound.main I R₀ hR₀ z hz y hy hprice
