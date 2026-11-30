-- Prove2me | solution 1 for LinMatroidSecretary.Online.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:04:20.871863+00:00
-- url     : https://prove2.me/submissions/ba864d52-842c-40d9-a3e0-56ba47624c2f

import Mathlib
import Theorems.hex_af.hex_7c.Thm_LinMatroidSecretary_Online_gp_supermodular

open LinMatroidSecretary.Online

namespace UNC

variable {F : Type*} [Field F] {d : ℕ}

lemma expect_congr (μ : Dist F d) (f g : Submodule F (Fin d → F) → ℝ)
    (h : ∀ W ∈ μ.support, f W = g W) : expect μ f = expect μ g := by
  unfold expect Finsupp.sum
  exact Finset.sum_congr rfl fun W hW => by show μ W * f W = μ W * g W; rw [h W hW]

lemma expect_lin (μ : Dist F d) (f g : Submodule F (Fin d → F) → ℝ) (s t : ℝ) :
    expect μ (fun W => s * f W + t * g W) = s * expect μ f + t * expect μ g := by
  unfold expect Finsupp.sum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun W _ => by ring

lemma cont_expect {E : Type*} [TopologicalSpace E] (μ : Dist F d)
    (g : E → Submodule F (Fin d → F) → ℝ) (hg : ∀ W, Continuous fun p => g p W) :
    Continuous fun p => expect μ (g p) := by
  unfold expect Finsupp.sum
  exact continuous_finsetSum _ fun W _ => continuous_const.mul (hg W)

lemma chain_of_comparable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    ∀ (n : ℕ) (s : Finset (Submodule F V)), s.card = n → (∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a) →
    ∃ C : List (Submodule F V), C.Pairwise (· < ·) ∧ ∀ x, x ∈ C ↔ x ∈ s := by
  classical
  intro n
  induction n with
  | zero => intro s hs _; exact ⟨[], List.Pairwise.nil, fun x => by simp [Finset.card_eq_zero.1 hs]⟩
  | succ n ih =>
    intro s hs hcmp
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, hm, hmin⟩ := s.exists_min_image (fun x => Module.finrank F x) hne
    have hle : ∀ b ∈ s, m ≤ b := by
      intro b hb
      rcases hcmp m hm b hb with h | h
      · exact h
      · rw [Submodule.eq_of_le_of_finrank_le h (hmin b hb)]
    obtain ⟨C, hC, hmem⟩ := ih (s.erase m) (by rw [Finset.card_erase_of_mem hm, hs]; rfl)
      (fun a ha b hb => hcmp a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
    refine ⟨m :: C, List.pairwise_cons.2 ⟨fun x hx => ?_, hC⟩, fun x => ?_⟩
    · have hx' := (hmem x).1 hx
      exact lt_of_le_of_ne (hle x (Finset.mem_of_mem_erase hx'))
        (fun h => (Finset.ne_of_mem_erase hx') h.symm)
    · simp only [List.mem_cons, hmem, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, h⟩) <;> assumption
      · intro hx
        by_cases h : x = m
        · exact Or.inl h
        · exact Or.inr ⟨h, hx⟩

lemma sep_lemma {κ : Type*} [Fintype κ] [DecidableEq κ] (K : Set (κ → ℝ)) (hK : Convex ℝ K)
    (hKc : IsCompact K) (hdis : ∀ a ∈ K, ¬ (∀ L, a L ≤ 0)) :
    ∃ lam : κ → ℝ, (∀ L, 0 ≤ lam L) ∧ ∃ c : ℝ, 0 < c ∧ ∀ a ∈ K, c ≤ ∑ L, lam L * a L := by
  obtain ⟨f, u, w, hfu, huw, hwf⟩ := geometric_hahn_banach_compact_closed hK hKc
    (convex_Iic (0 : κ → ℝ)) isClosed_Iic
    (Set.disjoint_left.2 fun a ha ha' => hdis a ha fun L => ha' L)
  have hrep : ∀ y : κ → ℝ, f y = ∑ L, y L * f (Pi.single L 1) := by
    intro y
    conv_lhs => rw [show y = ∑ L, y L • (Pi.single L (1:ℝ) : κ → ℝ) by
      ext x; simp [Pi.single_apply]]
    rw [map_sum]
    simp [map_smul]
  have hw : w < 0 := by simpa using hwf 0 (Set.mem_Iic.2 le_rfl)
  refine ⟨fun L => - f (Pi.single L 1), fun L => ?_, -u, by linarith, fun a ha => ?_⟩
  · by_contra hpos
    have hfpos : 0 < f (Pi.single L 1) := by linarith [not_le.1 hpos]
    set t := -w / f (Pi.single L 1) with ht_def
    have ht : 0 ≤ t := div_nonneg (by linarith) hfpos.le
    have hmem : (-(t • (Pi.single L (1:ℝ) : κ → ℝ))) ∈ Set.Iic (0 : κ → ℝ) := by
      intro x
      have h0 : 0 ≤ (Pi.single L (1:ℝ) : κ → ℝ) x := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      nlinarith
    have := hwf _ hmem
    rw [map_neg, map_smul, smul_eq_mul, ht_def, div_mul_cancel₀ _ hfpos.ne'] at this
    linarith
  · have h1 := hfu a ha
    rw [hrep a] at h1
    have h2 : ∑ L, a L * f (Pi.single L 1) = - ∑ L, (- f (Pi.single L 1)) * a L := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma OPT_sub (v : ι → Fin d → F) (X : Finset ι) : OPT F v X ⊆ X := by
  classical
  intro e he
  unfold OPT OrdinalMSP.Forbidden.opt at he
  exact (Finset.mem_filter.1 he).1

lemma gp_congr (v : ι → Fin d → F) (X : Finset ι) (k : ℕ) (μ : ι → Dist F d)
    (p q : ι → Submodule F (Fin d → F) → ℝ)
    (h : ∀ e ∈ X, ∀ W ∈ (μ e).support, p e W = q e W) (L : Submodule F (Fin d → F)) :
    gp v X k μ p L = gp v X k μ q L := by
  unfold gp
  congr 1
  exact Finset.sum_congr rfl fun e he => expect_congr _ _ _ fun W hW => by rw [h e he W hW]

lemma InP_congr (v : ι → Fin d → F) (X : Finset ι) (k : ℕ) (μ : ι → Dist F d)
    (p q : ι → Submodule F (Fin d → F) → ℝ)
    (h : ∀ e ∈ X, ∀ W ∈ (μ e).support, p e W = q e W) : InP v X k μ p → InP v X k μ q := by
  rintro ⟨h1, h2, h3⟩
  refine ⟨fun e he W hW => ?_, fun e he W hW hc => ?_, fun e he => ?_⟩
  · rw [← h e he W hW]; exact h1 e he W hW
  · rw [← h e he W hW]; exact h2 e he W hW hc
  · rw [← h3 e he]
    exact (expect_congr _ _ _ fun W hW => (h e (OPT_sub v X he) W hW)).symm

lemma gp_affine (v : ι → Fin d → F) (X : Finset ι) (k : ℕ) (μ : ι → Dist F d)
    (p q : ι → Submodule F (Fin d → F) → ℝ) (s t : ℝ) (hst : s + t = 1)
    (L : Submodule F (Fin d → F)) :
    gp v X k μ (s • p + t • q) L = s * gp v X k μ p L + t * gp v X k μ q L := by
  unfold gp
  have key : ∀ e, expect (μ e) (fun W => (s • p + t • q) e W * Delta v e W L) =
      s * expect (μ e) (fun W => p e W * Delta v e W L) +
        t * expect (μ e) (fun W => q e W * Delta v e W L) := by
    intro e
    rw [← expect_lin]
    congr 1; funext W; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination (((X.card : ℝ) - k) * (Module.finrank F L : ℝ) - ∑ e ∈ X, ue (μ e) L) * hst

lemma gp_cont (v : ι → Fin d → F) (X : Finset ι) (k : ℕ) (μ : ι → Dist F d)
    (L : Submodule F (Fin d → F)) :
    Continuous fun p : ι → Submodule F (Fin d → F) → ℝ => gp v X k μ p L := by
  unfold gp
  refine continuous_const.add (continuous_finsetSum _ fun e _ => ?_)
  exact cont_expect (μ e) (fun (p : ι → Submodule F (Fin d → F) → ℝ) W => p e W * Delta v e W L)
    fun W => by fun_prop

def P0 (v : ι → Fin d → F) (X : Finset ι) (k : ℕ) (μ : ι → Dist F d) :
    Set (ι → Submodule F (Fin d → F) → ℝ) :=
  {p | InP v X k μ p ∧ ∀ e W, ¬ (e ∈ X ∧ W ∈ (μ e).support) → p e W = 0}

lemma P0_convex (v : ι → Fin d → F) (X : Finset ι) (k : ℕ) (μ : ι → Dist F d) :
    Convex ℝ (P0 v X k μ) := by
  intro p hp q hq s t hs ht hst
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hp
  obtain ⟨⟨b1, b2, b3⟩, b4⟩ := hq
  refine ⟨⟨fun e he W hW => ?_, fun e he W hW hc => ?_, fun e he => ?_⟩, fun e W hn => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨x1, x2⟩ := a1 e he W hW
    obtain ⟨y1, y2⟩ := b1 e he W hW
    constructor <;> nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a2 e he W hW hc, b2 e he W hW hc]; ring
  · show expect (μ e) (fun W => s * p e W + t * q e W) = _
    rw [expect_lin, a3 e he, b3 e he]
    linear_combination ((k : ℝ) / ((X.card : ℝ) - 1)) * hst
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a4 e W hn, b4 e W hn]; ring

lemma P0_closed (v : ι → Fin d → F) (X : Finset ι) (k : ℕ) (μ : ι → Dist F d) :
    IsClosed (P0 v X k μ) := by
  have hc : ∀ e W, Continuous fun p : ι → Submodule F (Fin d → F) → ℝ => p e W :=
    fun e W => by fun_prop
  have hE : P0 v X k μ =
      ((⋂ e ∈ X, ⋂ W ∈ (μ e).support,
          {p : ι → Submodule F (Fin d → F) → ℝ | 0 ≤ p e W ∧ p e W ≤ 1}) ∩
        (⋂ e ∈ X, ⋂ W ∈ (μ e).support,
          {p : ι → Submodule F (Fin d → F) → ℝ | (e ∉ OPT F v X ∨ v e ∈ W) → p e W = 0}) ∩
        (⋂ e ∈ OPT F v X,
          {p : ι → Submodule F (Fin d → F) → ℝ | expect (μ e) (p e) = (k : ℝ) / ((X.card : ℝ) - 1)})) ∩
        (⋂ e, ⋂ W, {p : ι → Submodule F (Fin d → F) → ℝ |
          ¬ (e ∈ X ∧ W ∈ (μ e).support) → p e W = 0}) := by
    ext p
    simp only [P0, InP, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    tauto
  rw [hE]
  refine ((IsClosed.inter (IsClosed.inter ?_ ?_) ?_)).inter ?_
  · exact isClosed_biInter fun e _ => isClosed_biInter fun W _ =>
      (isClosed_le continuous_const (hc e W)).inter (isClosed_le (hc e W) continuous_const)
  · refine isClosed_biInter fun e _ => isClosed_biInter fun W _ => ?_
    by_cases h : (e ∉ OPT F v X ∨ v e ∈ W)
    · simp only [h, true_implies]; exact isClosed_eq (hc e W) continuous_const
    · simp only [h, false_implies, Set.setOf_true]; exact isClosed_univ
  · exact isClosed_biInter fun e _ =>
      isClosed_eq (cont_expect (μ e) (fun (p : ι → Submodule F (Fin d → F) → ℝ) => p e) fun W => hc e W) continuous_const
  · refine isClosed_iInter fun e => isClosed_iInter fun W => ?_
    by_cases h : (e ∈ X ∧ W ∈ (μ e).support)
    · simp [h]
    · simp only [h, not_false_eq_true, true_implies]; exact isClosed_eq (hc e W) continuous_const

end UNC

open UNC

theorem solution {F : Type*} [Field F] [Fintype F] {d : ℕ} {ι : Type*} [Fintype ι]
    [LinearOrder ι] (v : ι → Fin d → F) (X : Finset ι) (k : ℕ) (hk : 1 ≤ k) (hkX : k < X.card)
    (μ : ι → Dist F d) (hμ : StandingFamily v X k μ)
    (hchain : ∀ C : List (Submodule F (Fin d → F)), C.IsChain (· < ·) →
      (∀ L ∈ C, L ≤ spanOf v X) →
      ∃ p : ι → Submodule F (Fin d → F) → ℝ, InP v X k μ p ∧ ∀ L ∈ C, gp v X k μ p L ≤ 0) :
    ∃ p : ι → Submodule F (Fin d → F) → ℝ, InP v X k μ p ∧
      ∀ L : Submodule F (Fin d → F), L ≤ spanOf v X → gp v X k μ p L ≤ 0 := by
  classical
  by_contra hno
  let κ := {L : Submodule F (Fin d → F) // L ≤ spanOf v X}
  letI : Fintype κ := Fintype.ofFinite κ
  let P := P0 v X k μ
  let G : (ι → Submodule F (Fin d → F) → ℝ) → κ → ℝ := fun p L => gp v X k μ p L.1
  have hPc : IsCompact P := by
    refine (isCompact_univ_pi fun (_ : ι) => isCompact_univ_pi
      fun (_ : Submodule F (Fin d → F)) => isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset
      (P0_closed v X k μ) ?_
    rintro p ⟨hp, hz⟩ e _ W _
    by_cases h : e ∈ X ∧ W ∈ (μ e).support
    · exact hp.1 e h.1 W h.2
    · rw [hz e W h]; exact ⟨le_rfl, zero_le_one⟩
  have hGc : Continuous G := continuous_pi fun L => gp_cont v X k μ L.1
  have hK : Convex ℝ (G '' P) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ s t hs ht hst
    refine ⟨s • p + t • q, P0_convex v X k μ hp hq hs ht hst, ?_⟩
    funext L
    simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact gp_affine v X k μ p q s t hst L.1
  obtain ⟨lam0, hlam0, c, hc, hlc⟩ := sep_lemma (G '' P) hK (hPc.image hGc) (by
    rintro a ⟨p, hp, rfl⟩ hle
    exact hno ⟨p, hp.1, fun L hL => hle ⟨L, hL⟩⟩)
  set M := ∑ L, lam0 L
  let S : Set (κ → ℝ) :=
    {lam | (∀ L, 0 ≤ lam L) ∧ ∑ L, lam L = M ∧ ∀ p ∈ P, c ≤ ∑ L, lam L * G p L}
  have hS0 : lam0 ∈ S := ⟨hlam0, rfl, fun p hp => hlc _ ⟨p, hp, rfl⟩⟩
  have hSc : IsCompact S := by
    refine (isCompact_univ_pi fun (_ : κ) => isCompact_Icc (a := (0:ℝ)) (b := M)).of_isClosed_subset
      ?_ ?_
    · have e : S = Set.Ici 0 ∩ ({lam : κ → ℝ | ∑ L, lam L = M} ∩
          ⋂ p ∈ P, {lam : κ → ℝ | c ≤ ∑ L, lam L * G p L}) := by
        ext lam
        simp only [S, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter, Set.mem_setOf_eq, Pi.le_def,
          Pi.zero_apply]
      rw [e]
      exact isClosed_Ici.inter ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_biInter fun p _ => isClosed_le continuous_const (by fun_prop)))
    · rintro lam ⟨h1, h2, -⟩ L _
      exact ⟨h1 L, h2 ▸ Finset.single_le_sum (fun i _ => h1 i) (Finset.mem_univ L)⟩
  obtain ⟨lam, hlamS, hmax⟩ := hSc.exists_isMaxOn ⟨lam0, hS0⟩
    (f := fun lam : κ → ℝ => ∑ L, lam L * (Module.finrank F L.1 : ℝ) ^ 2) (by fun_prop)
  have hcomp : ∀ L H : κ, 0 < lam L → 0 < lam H → L.1 ≤ H.1 ∨ H.1 ≤ L.1 := by
    intro L H hL hH
    by_contra hLH
    push Not at hLH
    obtain ⟨h1, h2⟩ := hLH
    let I : κ := ⟨L.1 ⊓ H.1, inf_le_left.trans L.2⟩
    let U : κ := ⟨L.1 ⊔ H.1, sup_le L.2 H.2⟩
    have hIL : I ≠ L := fun h => h1 (inf_eq_left.1 (congrArg Subtype.val h))
    have hIH : I ≠ H := fun h => h2 (inf_eq_right.1 (congrArg Subtype.val h))
    have hUL : U ≠ L := fun h => h2 (sup_eq_left.1 (congrArg Subtype.val h))
    have hUH : U ≠ H := fun h => h1 (sup_eq_right.1 (congrArg Subtype.val h))
    have hLH : L ≠ H := fun h => h1 (h ▸ le_rfl)
    have hIU : I ≠ U := by
      intro h
      have h' : L.1 ⊓ H.1 = L.1 ⊔ H.1 := congrArg Subtype.val h
      exact h1 (calc L.1 ≤ L.1 ⊔ H.1 := le_sup_left
        _ = L.1 ⊓ H.1 := h'.symm
        _ ≤ H.1 := inf_le_right)
    let δ : κ → ℝ := fun x => (if x = I then 1 else 0) + (if x = U then 1 else 0) -
      (if x = L then 1 else 0) - (if x = H then 1 else 0)
    have hδ : ∀ g : κ → ℝ, ∑ x, δ x * g x = g I + g U - g L - g H := by
      intro g
      simp only [δ, add_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      have e1 : ∀ a : κ, (∑ x : κ, if x = a then g x else 0) = g a := fun a => by
        rw [Finset.sum_eq_single a (fun b _ hb => if_neg hb) (fun h => absurd (Finset.mem_univ a) h),
          if_pos rfl]
      rw [e1, e1, e1, e1]
    set t := min (lam L) (lam H) with ht_def
    have ht : 0 < t := lt_min hL hH
    let lam' : κ → ℝ := fun x => lam x + t * δ x
    have hsum : ∀ g : κ → ℝ, ∑ x, lam' x * g x =
        ∑ x, lam x * g x + t * (g I + g U - g L - g H) := by
      intro g
      rw [← hδ g, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [lam']; ring
    have hS' : lam' ∈ S := by
      refine ⟨fun x => ?_, ?_, fun p hp => ?_⟩
      · have hlx : 0 ≤ lam x := hlamS.1 x
        by_cases hxL : x = L
        · rw [hxL]
          have : δ L = -1 := by
            simp [δ, hIL.symm, hUL.symm, hLH]
          simp only [lam', this]
          have := min_le_left (lam L) (lam H)
          linarith
        by_cases hxH : x = H
        · rw [hxH]
          have : δ H = -1 := by
            simp [δ, hIH.symm, hUH.symm, hLH.symm]
          simp only [lam', this]
          have := min_le_right (lam L) (lam H)
          linarith
        · have : 0 ≤ δ x := by
            simp only [δ, hxL, hxH, if_false, sub_zero]
            split_ifs <;> norm_num
          simp only [lam']
          nlinarith
      · have := hsum (fun _ => 1)
        simp only [mul_one] at this
        rw [this, hlamS.2.1]; ring
      · rw [hsum (G p)]
        have hsup := gp_supermodular v X k hk hkX μ hμ p hp.1 L.1 H.1 L.2 H.2
        have hc' := hlamS.2.2 p hp
        simp only [G]
        simp only [G] at hc'
        nlinarith
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq L.1 H.1
    have hlt1 : Module.finrank F ↥(L.1 ⊓ H.1) < Module.finrank F ↥L.1 :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left
        (fun h => h1 (inf_eq_left.1 h)))
    have hlt2 : Module.finrank F ↥(L.1 ⊓ H.1) < Module.finrank F ↥H.1 :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_right
        (fun h => h2 (inf_eq_right.1 h)))
    have hmodR : (Module.finrank F ↥(L.1 ⊔ H.1) : ℝ) + Module.finrank F ↥(L.1 ⊓ H.1) =
        Module.finrank F ↥L.1 + Module.finrank F ↥H.1 := by exact_mod_cast hmod
    have hlt1R : (Module.finrank F ↥(L.1 ⊓ H.1) : ℝ) < Module.finrank F ↥L.1 := by
      exact_mod_cast hlt1
    have hlt2R : (Module.finrank F ↥(L.1 ⊓ H.1) : ℝ) < Module.finrank F ↥H.1 := by
      exact_mod_cast hlt2
    have hle := hmax hS'
    simp only [Set.mem_setOf_eq] at hle
    rw [hsum] at hle
    have hpos : 0 < (Module.finrank F ↥I.1 : ℝ) ^ 2 + (Module.finrank F ↥U.1 : ℝ) ^ 2 -
        (Module.finrank F ↥L.1 : ℝ) ^ 2 - (Module.finrank F ↥H.1 : ℝ) ^ 2 := by
      show 0 < (Module.finrank F ↥(L.1 ⊓ H.1) : ℝ) ^ 2 + (Module.finrank F ↥(L.1 ⊔ H.1) : ℝ) ^ 2 -
        (Module.finrank F ↥L.1 : ℝ) ^ 2 - (Module.finrank F ↥H.1 : ℝ) ^ 2
      nlinarith [mul_pos (sub_pos.2 hlt1R) (sub_pos.2 hlt2R)]
    nlinarith [mul_pos ht hpos]
  -- the support of lam is a chain
  let supp : Finset (Submodule F (Fin d → F)) :=
    (Finset.univ.filter fun L : κ => 0 < lam L).image Subtype.val
  have hsupp : ∀ L : κ, 0 < lam L → L.1 ∈ supp := fun L hL =>
    Finset.mem_image.2 ⟨L, Finset.mem_filter.2 ⟨Finset.mem_univ _, hL⟩, rfl⟩
  obtain ⟨C, hCp, hCmem⟩ := chain_of_comparable supp.card supp rfl (by
    intro a ha b hb
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.1 hb
    exact hcomp L H (Finset.mem_filter.1 hL).2 (Finset.mem_filter.1 hH).2)
  obtain ⟨p₁, hp₁, hg₁⟩ := hchain C hCp.isChain (by
    intro L hL
    obtain ⟨L', _, rfl⟩ := Finset.mem_image.1 ((hCmem L).1 hL)
    exact L'.2)
  let p₀ : ι → Submodule F (Fin d → F) → ℝ :=
    fun e W => if e ∈ X ∧ W ∈ (μ e).support then p₁ e W else 0
  have heq : ∀ e ∈ X, ∀ W ∈ (μ e).support, p₁ e W = p₀ e W := by
    intro e he W hW
    simp only [p₀, he, hW, and_self, if_true]
  have hp₀ : p₀ ∈ P := ⟨InP_congr v X k μ p₁ p₀ heq hp₁, fun e W h => by simp only [p₀, h, if_false]⟩
  have hcle := hlamS.2.2 p₀ hp₀
  have hle0 : ∑ L, lam L * G p₀ L ≤ 0 := by
    refine Finset.sum_nonpos fun L _ => ?_
    rcases (hlamS.1 L).lt_or_eq with hpos | hzero
    · have hgL : G p₀ L ≤ 0 := by
        simp only [G]
        rw [← gp_congr v X k μ p₁ p₀ heq L.1]
        exact hg₁ L.1 ((hCmem L.1).2 (hsupp L hpos))
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le hgL
    · rw [← hzero, zero_mul]
  linarith
