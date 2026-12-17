-- Prove2me | solution 1 for StableFairRandom.fractional_exchange_slopes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:25:32.213135+00:00
-- url     : https://prove2.me/submissions/c060fa5b-68eb-48c9-914d-8b1878a997b3

import Definitions.hex_25.hex_b3.Def_DiscreteConvex_MConvexSetsB_IntEmbed
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0b.hex_15.Def_ConstrainedTrading_MNatConvexSet
import Theorems.hex_53.hex_fc.Thm_ConstrainedTrading_theorem_2_2_mnat_intersection_hull
import Definitions.hex_2e.hex_b5.Def_StableFairRandom_Lottery
import Theorems.hex_df.hex_80.Thm_DiscreteConvex_MConvexFunctions_mnat_convex_iff_exchange_axiom
import Theorems.hex_22.hex_b2.Thm_DiscreteConvex_MConvexSetsB_mconvex_intersection_hull
open StableFairRandom ConstrainedTrading Matrix
open scoped BigOperators
private theorem contact {E T : Type*} [Fintype E] [Fintype T]
    (z : T → E → ℝ) (u : T → ℝ) (x : E → ℝ)
    (hx : x ∈ convexHull ℝ (Set.range z)) :
    ∃ (a : ℝ) (p : E → ℝ), (∀ t, u t ≤ a + p ⬝ᵥ z t) ∧
      x ∈ convexHull ℝ (z '' {t | u t = a + p ⬝ᵥ z t}) := by
  classical
  let A : Matrix T (Option E) ℝ := fun t => Option.elim' 1 (z t)
  let c : Option E → ℝ := Option.elim' 1 x
  obtain ⟨K, hK⟩ := (Set.finite_range u).bddAbove
  have hp : ∃ s, A *ᵥ s ≤ -u := by
    refine ⟨Pi.single none (-K), fun t => ?_⟩
    change (A t) ⬝ᵥ Pi.single none (-K) ≤ -u t
    simpa [dotProduct, A, Pi.single_apply] using neg_le_neg (hK (Set.mem_range_self t))
  have hd : ∃ l, 0 ≤ l ∧ Aᵀ *ᵥ l = c := by
    obtain ⟨ι, _, w, v, hw, h1, hv, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose t ht using hv
    let l := fun j => ∑ i, if t i = j then w i else 0
    refine ⟨l, fun j => Finset.sum_nonneg fun i _ => by split <;> simp_all, ?_⟩
    funext e
    change ∑ j, A j e * l j = c e
    simp only [l, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    cases e with
    | none => simpa [A, c, Option.elim'] using h1
    | some e =>
      have hh := congrFun hsum e
      simpa [A, c, Option.elim', ht, Finset.sum_apply, mul_comm] using hh
  obtain ⟨s, l, hs, hl, hm, heq, _⟩ := LP.strong_duality_matrix A (-u) c hp hd
  have H (t : T) : u t ≤ -s none + (fun e => -s (some e)) ⬝ᵥ z t := by
    have h := hs t
    change ∑ b, A t b * s b ≤ -u t at h
    rw [Fintype.sum_option] at h
    simp only [A, Option.elim', one_mul] at h
    change u t ≤ -s none + ∑ e, -s (some e) * z t e
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [show (∑ e, s (some e) * z t e) = ∑ e, z t e * s (some e) by simp [mul_comm]]
    linarith
  have row (e : Option E) : ∑ t, A t e * l t = c e := congrFun hm e
  have h1 : ∑ t, l t = 1 := by simpa [A, c, Option.elim'] using row none
  have hmean (e : E) : ∑ t, l t * z t e = x e := by
    simpa [A, c, Option.elim', mul_comm] using row (some e)
  have slack (t : T) : 0 ≤ l t * ((-u) t - (A *ᵥ s) t) :=
    mul_nonneg (hl t) (sub_nonneg.mpr (hs t))
  have zero : ∑ t, l t * ((-u) t - (A *ᵥ s) t) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    change l ⬝ᵥ (-u) - l ⬝ᵥ (A *ᵥ s) = 0
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hm, heq, dotProduct_comm l]
    exact sub_self _
  let S := Finset.univ.filter (fun t => l t ≠ 0)
  refine ⟨-s none, fun e => -s (some e), H, ?_⟩
  have hxsum : ∑ t ∈ S, l t • z t = x := by
    ext e
    rw [← hmean]
    simp only [S, Finset.sum_filter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_apply, Pi.zero_apply]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  rw [← hxsum]
  apply (convex_convexHull ℝ _).sum_mem (t := S) (fun t _ => hl t)
  · rw [← h1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => slack t)).mp zero t (Finset.mem_univ t)
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht')
    apply subset_convexHull ℝ _
    refine ⟨t, ?_, rfl⟩
    change -u t = ∑ b, A t b * s b at hh
    rw [Fintype.sum_option] at hh
    simp only [A, Option.elim', one_mul] at hh
    change u t = -s none + ∑ e, -s (some e) * z t e
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [show (∑ e, s (some e) * z t e) = ∑ e, z t e * s (some e) by simp [mul_comm]]
    linarith
private theorem hull_lottery {E T : Type*} (B : Set T) (z : T → E → ℝ) (x : E → ℝ)
    (hx : x ∈ convexHull ℝ (z '' B)) :
    ∃ μ : T →₀ ℝ, IsDistribution μ ∧ (∀ t ∈ μ.support, t ∈ B) ∧
      ∀ e, μ.sum (fun t l => l * z t e) = x e := by
  classical
  obtain ⟨ι, _, w, v, hw, h1, hv, heq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose t ht htv using hv
  let weights := Finsupp.equivFunOnFinite.symm w
  let μ := weights.mapDomain t
  have eval (i : ι) : weights i = w i := rfl
  have sum_eq (f : T → ℝ) : μ.sum (fun t l => l * f t) = ∑ i, w i * f (t i) := by
    change (weights.mapDomain t).sum _ = _
    rw [Finsupp.sum_mapDomain_index (h := fun t l => l * f t) (by simp) (by intros; apply add_mul)]
    rw [Finsupp.sum_fintype _ _ (by simp)]
    rfl
  refine ⟨μ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s
    by_cases h : s ∈ μ.support
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
      exact (Finsupp.mapDomain_apply_eq_sum t weights).symm ▸ Finset.sum_nonneg (fun i _ => hw i)
    · exact le_of_eq (Finsupp.notMem_support_iff.mp h).symm
  · simpa using (sum_eq (fun _ => 1)).trans (by simpa using h1)
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    exact ht i
  · intro e
    rw [sum_eq]
    simpa [htv, Finset.sum_apply] using congrFun heq e
private theorem realval (v : WithBot ℝ) (h : v ≠ ⊥) :
    wbToEReal v = ((v.unbotD 0 : ℝ) : EReal) := by
  lift v to ℝ using h
  rfl

private theorem expected {T : Type*} (w : T →₀ ℝ) (g : T → WithBot ℝ)
    (h : ∀ t ∈ w.support, g t ≠ ⊥) :
    lotteryValue g w = ((w.sum fun t l => l * (g t).unbotD 0 : ℝ) : EReal) := by
  classical
  unfold lotteryValue Finsupp.sum
  have castsum (S : Finset T) (f : T → ℝ) :
      ((∑ t ∈ S, f t : ℝ) : EReal) = ∑ t ∈ S, (f t : EReal) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [ha, EReal.coe_add, ih]
  rw [castsum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only
  rw [realval _ (h t ht), EReal.coe_mul]

private theorem expected_le {T E : Type*} (w : T →₀ ℝ) (hw : IsDistribution w)
    (p : T → E → ℤ) (g : (E → ℤ) → WithBot ℝ)
    (hd : ∀ t ∈ w.support, g (p t) ≠ ⊥) :
    ((w.sum fun t l => l * (g (p t)).unbotD 0 : ℝ) : EReal) ≤
      concaveExt g (fun e => w.sum fun t l => l * (p t e : ℝ)) := by
  classical
  let μ := w.mapDomain p
  have sum_eq (f : (E → ℤ) → ℝ) :
      (μ.sum fun z l => l * f z) = w.sum fun t l => l * f (p t) :=
    Finsupp.sum_mapDomain_index (by simp) (by intros; apply add_mul)
  have pos (z) (hz : z ∈ μ.support) : 0 < μ z := by
    apply lt_of_le_of_ne _ (Ne.symm (Finsupp.mem_support_iff.mp hz))
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    dsimp [μ]
    rw [Finsupp.mapDomain_apply_eq_sum]
    exact Finset.sum_nonneg fun t _ => hw.1 t
  have hgd (z) (hz : z ∈ μ.support) : g z ≠ ⊥ := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    exact hd t ht
  apply le_sSup
  refine ⟨μ.support, μ, ⟨pos, ?_, fun e => sum_eq _⟩, ?_⟩
  · exact (by simpa [Finsupp.sum] using (sum_eq (fun _ => 1)) : _ = ∑ t ∈ w.support, w t).trans hw.2
  · rw [← sum_eq (fun z => (g z).unbotD 0), ← expected μ g hgd]
    rfl

open DiscreteConvex.MConvexSetsB
private theorem convexrep_mem {E : Type*} (x : E → ℝ) (S : Finset (E → ℤ))
    (w : (E → ℤ) → ℝ) (hr : IsConvexRep x S w) (B : Set (E → ℤ)) (hb : ↑S ⊆ B) :
    x ∈ convexHull ℝ (IntEmbed B) := by
  have hsum : ∑ t ∈ S, w t • intToReal t = x := by
    ext e
    simpa [Finset.sum_apply, intToReal] using hr.2.2 e
  rw [← hsum]
  exact (convex_convexHull ℝ _).sum_mem (fun t ht => (hr.1 t ht).le) hr.2.1
    (fun t ht => subset_convexHull ℝ _ ⟨t, hb ht, rfl⟩)

private theorem badrep {E : Type*} (g : (E → ℤ) → WithBot ℝ) (x : E → ℝ)
    (S : Finset (E → ℤ)) (w) (hr : IsConvexRep x S w) (z) (hz : z ∈ S) (hg : g z = ⊥) :
    repValue g S w = ⊥ := by
  classical
  unfold repValue
  rw [← Finset.add_sum_erase _ _ hz, hg]
  simp [WithBot.recBotCoe, EReal.coe_mul_bot_of_pos (hr.1 z hz)]

private theorem mem_dom_hull {E : Type*} (g : (E → ℤ) → WithBot ℝ) (x : E → ℝ)
    (hx : concaveExt g x ≠ ⊥) : x ∈ convDom g := by
  classical
  by_contra h
  apply hx
  apply le_antisymm _ bot_le
  apply sSup_le
  rintro _ ⟨S, w, hr, rfl⟩
  by_cases hd : ∀ t ∈ S, g t ≠ ⊥
  · exact (h (convexrep_mem x S w hr _ hd)).elim
  · push Not at hd
    obtain ⟨t, ht, hgt⟩ := hd
    exact (badrep g x S w hr t ht hgt).le

private theorem sum_affine {E T : Type*} [Fintype E] (S : Finset T) (w : T → ℝ)
    (z : T → E → ℝ) (a : ℝ) (p x : E → ℝ) (h1 : ∑ t ∈ S, w t = 1)
    (hm : ∀ e, ∑ t ∈ S, w t * z t e = x e) :
    ∑ t ∈ S, w t * (a + p ⬝ᵥ z t) = a + p ⬝ᵥ x := by
  simp only [dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

private theorem affine_upper {E : Type*} [Fintype E] (g : (E → ℤ) → WithBot ℝ)
    (a : ℝ) (p : E → ℝ) (h : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t)) (x : E → ℝ) :
    concaveExt g x ≤ ((a + p ⬝ᵥ x : ℝ) : EReal) := by
  classical
  apply sSup_le
  rintro _ ⟨S, w, hr, rfl⟩
  by_cases hd : ∀ t ∈ S, g t ≠ ⊥
  · let μ := Finsupp.onFinset S (fun t => if t ∈ S then w t else 0) (by aesop)
    have hS : μ.support = S := by
      ext t
      simp only [Finsupp.mem_support_iff]
      by_cases ht : t ∈ S <;> simp [μ, ht, (fun h : t ∈ S => (hr.1 t h).ne')]
    have hw (t) (ht : t ∈ S) : μ t = w t := by simp [μ, ht]
    have hu : lotteryValue g μ = repValue g S w := by
      unfold lotteryValue repValue Finsupp.sum
      rw [hS]
      exact Finset.sum_congr rfl fun t ht => by simp only [hw t ht, wbToEReal]
    rw [← hu, expected μ g (hS ▸ hd), EReal.coe_le_coe_iff]
    unfold Finsupp.sum
    rw [hS, ← sum_affine S w intToReal a p x hr.2.1 hr.2.2]
    apply Finset.sum_le_sum
    intro t ht
    rw [hw t ht]
    exact mul_le_mul_of_nonneg_left ((WithBot.unbotD_le_iff (fun h => ((hd t ht) h).elim)).2 (h t)) (hr.1 t ht).le
  · push Not at hd
    obtain ⟨t, ht, hgt⟩ := hd
    rw [badrep g x S w hr t ht hgt]
    exact bot_le

private theorem exists_contact {E : Type*} [Fintype E] (q : ℕ) (g : (E → ℤ) → WithBot ℝ)
    (hb : DomInBox q g) (x : E → ℝ) (hx : x ∈ convDom g) :
    ∃ (a : ℝ) (p : E → ℝ), (∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t)) ∧
      x ∈ convexHull ℝ (IntEmbed {t | g t = ↑(a + p ⬝ᵥ intToReal t)}) := by
  classical
  let D := {t : E → ℤ | g t ≠ ⊥}
  have hfin : D.Finite := (Set.finite_Icc (0 : E → ℤ) (fun _ => (q : ℤ))).subset
    fun t ht => ⟨fun e => (hb t ht e).1, fun e => (hb t ht e).2⟩
  letI := hfin.fintype
  have he : Set.range (fun t : D => intToReal t.1) = intToReal '' D := by ext z; simp [Set.mem_range, Set.mem_image]
  obtain ⟨a, p, hu, hc⟩ := contact (fun t : D => intToReal t.1)
    (fun t => (g t.1).unbotD 0) x (he ▸ hx)
  refine ⟨a, p, ?_, convexHull_mono ?_ hc⟩
  · intro t
    by_cases ht : g t = ⊥
    · simp [ht]
    · obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp ht
      have H := hu ⟨t, ht⟩
      simp only [← hv, WithBot.unbotD_coe] at H
      rw [← hv]
      exact WithBot.coe_le_coe.mpr H
  · rintro _ ⟨⟨t, ht⟩, ht', rfl⟩
    refine ⟨t, ?_, rfl⟩
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp ht
    change (g t).unbotD 0 = a + p ⬝ᵥ intToReal t at ht'
    change g t = ↑(a + p ⬝ᵥ intToReal t)
    rw [← ht', ← hv]
    rfl

private theorem contact_exchange {E : Type*} [Fintype E] [DecidableEq E]
    (g : (E → ℤ) → WithBot ℝ) (hg : MNatConcave g) (a : ℝ) (p : E → ℝ)
    (h : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t)) :
    MNatConvexSet {t | g t = ↑(a + p ⬝ᵥ intToReal t)} := by
  intro x hx y hy u hu
  let L (t : E → ℤ) := a + p ⬝ᵥ intToReal t
  change g x = ↑(L x) at hx
  change g y = ↑(L y) at hy
  have transfer (v w : E → ℤ) (hs : ∀ e, x e + y e = v e + w e)
      (he : g x + g y ≤ g v + g w) : g v = ↑(L v) ∧ g w = ↑(L w) := by
    rw [hx, hy, ← WithBot.coe_add] at he
    have hv : g v ≠ ⊥ := by intro hv; simp [hv] at he
    have hw : g w ≠ ⊥ := by intro hw; simp [hw] at he
    obtain ⟨c, hc⟩ := WithBot.ne_bot_iff_exists.mp hv
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hw
    rw [← hc, ← hd, ← WithBot.coe_add, WithBot.coe_le_coe] at he
    have H (e) : intToReal x e + intToReal y e = intToReal v e + intToReal w e := by
      unfold intToReal
      exact_mod_cast hs e
    have hl : L x + L y = L v + L w := by
      dsimp [L]
      have eq : intToReal x + intToReal y = intToReal v + intToReal w := funext H
      have := congrArg (p ⬝ᵥ ·) eq
      rw [dotProduct_add, dotProduct_add] at this
      linarith
    have hc' : c ≤ L v := WithBot.coe_le_coe.mp (hc ▸ h v)
    have hd' : d ≤ L w := WithBot.coe_le_coe.mp (hd ▸ h w)
    rw [← hc, ← hd]
    exact ⟨congrArg _ (show c = L v by linarith), congrArg _ (show d = L w by linarith)⟩
  rcases hg x y (hx ▸ WithBot.coe_ne_bot) (hy ▸ WithBot.coe_ne_bot) u hu with hm | ⟨v, hv, hm⟩
  · left
    exact transfer _ _ (fun e => by ring) hm
  · exact Or.inr ⟨v, hv, transfer _ _ (fun e => by ring) hm⟩

private theorem contact_value {E T : Type*} [Fintype E] (g : (E → ℤ) → WithBot ℝ)
    (a : ℝ) (p x : E → ℝ) (hu : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t))
    (μ : T →₀ ℝ) (hμ : IsDistribution μ) (z : T → E → ℤ)
    (hm : ∀ e, μ.sum (fun t l => l * (z t e : ℝ)) = x e)
    (ht : ∀ t ∈ μ.support, g (z t) = ↑(a + p ⬝ᵥ intToReal (z t))) :
    lotteryValue (fun t => g (z t)) μ = concaveExt g x := by
  have hd (t) (h : t ∈ μ.support) : g (z t) ≠ ⊥ := ht t h ▸ WithBot.coe_ne_bot
  rw [expected μ _ hd]
  have hobj : μ.sum (fun t l => l * (g (z t)).unbotD 0) = a + p ⬝ᵥ x := by
    rw [← sum_affine μ.support μ (fun t => intToReal (z t)) a p x hμ.2 hm]
    exact Finset.sum_congr rfl fun t h => by simp only [ht t h, WithBot.unbotD_coe]
  refine le_antisymm ?_ ?_
  · have H := expected_le μ hμ z g hd
    have eq : (fun e => μ.sum fun t l => l * (z t e : ℝ)) = x := funext hm
    rwa [eq] at H
  · rw [hobj]
    exact affine_upper g a p hu x

private theorem contact_exact {E : Type*} [Fintype E] (g : (E → ℤ) → WithBot ℝ)
    (a : ℝ) (p x : E → ℝ) (hu : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t))
    (hx : x ∈ convexHull ℝ (IntEmbed {t | g t = ↑(a + p ⬝ᵥ intToReal t)})) :
    concaveExt g x = ((a + p ⬝ᵥ x : ℝ) : EReal) := by
  classical
  obtain ⟨μ,hμ,hS,hm⟩ := hull_lottery _ intToReal x hx
  have hd (t) (ht : t ∈ μ.support) : g t ≠ ⊥ := hS t ht ▸ WithBot.coe_ne_bot
  rw [← contact_value g a p x hu μ hμ id hm hS]
  change lotteryValue g μ = _
  rw [expected μ g hd]
  congr 1
  rw [← sum_affine μ.support μ intToReal a p x hμ.2 hm]
  apply Finset.sum_congr rfl
  intro t ht
  dsimp only
  rw [show g t = _ from hS t ht]
  rfl

private theorem ext_usc_convex {E : Type*} [Fintype E] (q : ℕ)
    (g : (E → ℤ) → WithBot ℝ) (hb : DomInBox q g) :
    UpperSemicontinuous (concaveExt g) ∧
      ∀ c : EReal, Convex ℝ {x | c ≤ concaveExt g x} := by
  classical
  let D := {t : E → ℤ | g t ≠ ⊥}
  have hfin : D.Finite := (Set.finite_Icc (0 : E → ℤ) (fun _ => (q : ℤ))).subset
    fun t ht => ⟨fun e => (hb t ht e).1, fun e => (hb t ht e).2⟩
  have hc : IsClosed (convDom g) := ((hfin.image intToReal).isCompact_convexHull ℝ).isClosed
  have hv : Convex ℝ (convDom g) := convex_convexHull ℝ _
  have HH (c : EReal) : IsClosed {x | c ≤ concaveExt g x} ∧ Convex ℝ {x | c ≤ concaveExt g x} := by
    induction c using EReal.rec with
    | bot => simp [convex_univ]
    | top =>
      have H : {x | (⊤ : EReal) ≤ concaveExt g x} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hnb : concaveExt g x ≠ ⊥ := by simp [top_unique h]
        obtain ⟨a,p,hu,hx⟩ := exists_contact _ _ hb _ (mem_dom_hull _ _ hnb)
        rw [contact_exact g a p x hu hx] at h
        exact (EReal.coe_ne_top _) (top_unique h)
      rw [H]
      exact ⟨isClosed_empty, convex_empty⟩
    | coe c =>
      let T := {v : ℝ × (E → ℝ) // ∀ t, g t ≤ ↑(v.1 + v.2 ⬝ᵥ intToReal t)}
      let B (v : T) := {x : E → ℝ | c ≤ v.1.1 + v.1.2 ⬝ᵥ x}
      have eq : {x | (c : EReal) ≤ concaveExt g x} = convDom g ∩ ⋂ v : T, B v := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · intro h
          have hn : concaveExt g x ≠ ⊥ := fun he => by simp [he] at h
          exact ⟨mem_dom_hull _ _ hn, fun v => EReal.coe_le_coe_iff.mp (h.trans
            (affine_upper g v.1.1 v.1.2 v.2 x))⟩
        · rintro ⟨hx, h⟩
          obtain ⟨a,p,hu,ht⟩ := exists_contact q g hb x hx
          rw [contact_exact g a p x hu ht, EReal.coe_le_coe_iff]
          exact h ⟨(a,p),hu⟩
      rw [eq]
      refine ⟨hc.inter (isClosed_iInter fun v => ?_), hv.inter (convex_iInter fun v => ?_)⟩
      · apply isClosed_le continuous_const
        unfold dotProduct
        fun_prop
      · intro x hx y hy a b ha hbb hab
        change c ≤ v.1.1 + v.1.2 ⬝ᵥ (a • x + b • y)
        change c ≤ v.1.1 + v.1.2 ⬝ᵥ x at hx
        change c ≤ v.1.1 + v.1.2 ⬝ᵥ y at hy
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
        simp only [smul_eq_mul]
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hx), mul_nonneg hbb (sub_nonneg.mpr hy),
          congrArg (· * (c - v.1.1)) hab]
  exact ⟨upperSemicontinuous_iff_isClosed_preimage.mpr fun c => (HH c).1, fun c => (HH c).2⟩

private theorem choice_geometry {E : Type*} [Fintype E] (q : ℕ)
    (g : (E → ℤ) → WithBot ℝ) (hb : DomInBox q g) (x : E → ℝ) (hx : 0 ≤ x) :
    (fracChoice g x).Nonempty ∧ IsCompact (fracChoice g x) ∧ Convex ℝ (fracChoice g x) := by
  obtain ⟨hu,hc⟩ := ext_usc_convex q g hb
  obtain ⟨y,hy,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn (Set.nonempty_Icc.mpr hx) isCompact_Icc (hu.upperSemicontinuousOn _)
  have eq : fracChoice g x = Set.Icc 0 x ∩ {z | concaveExt g y ≤ concaveExt g z} := by
    ext z
    constructor
    · intro h
      exact ⟨⟨h.1,h.2.1⟩,h.2.2 y hy.1 hy.2⟩
    · rintro ⟨hz,hh⟩
      exact ⟨hz.1,hz.2,fun w hw hwx => (hm ⟨hw,hwx⟩).trans hh⟩
  rw [eq]
  exact ⟨⟨y,hy,show concaveExt g y ≤ concaveExt g y from le_rfl⟩, isCompact_Icc.inter_right (hu.isClosed_preimage _),
    (convex_Icc _ _).inter (hc _)⟩
open ConstrainedTrading DiscreteConvex.MConvexSetsB
private def rowSet {K I J : Type*} (e : K ≃ I × J) (B : I → Set (J → ℤ)) : Set (K → ℤ) :=
  {x | ∀ i, (fun j => x (e.symm (i,j))) ∈ B i}

private theorem rows_exchange {K I J : Type*} [DecidableEq K] [DecidableEq J] [DecidableEq I]
    (e : K ≃ I × J) (B : I → Set (J → ℤ)) (hb : ∀ i, MNatConvexSet (B i)) :
    MNatConvexSet (rowSet e B) := by
  classical
  intro x hx y hy k hk
  obtain ⟨⟨i,j⟩,rfl⟩ := e.symm.surjective k
  have liftChi (a : I) (b : J) (c : I) (d : J) :
      CharVec (e.symm (a,b)) (e.symm (c,d)) = if c = a then CharVec b d else 0 := by
    simp [CharVec, Prod.ext_iff, ite_and]
  obtain h | ⟨j', hj', h⟩ := hb i _ (hx i) _ (hy i) j hk
  · left
    constructor
    · intro a
      by_cases ha : a = i
      · subst a; simpa only [liftChi, ite_true, eq_self] using h.1
      · simpa only [liftChi, if_neg ha, sub_zero] using hx a
    · intro a
      by_cases ha : a = i
      · subst a; simpa only [liftChi, ite_true, eq_self] using h.2
      · simpa only [liftChi, if_neg ha, add_zero] using hy a
  · right
    refine ⟨e.symm (i,j'), hj', ?_, ?_⟩
    · intro a
      by_cases ha : a = i
      · subst a; simpa only [liftChi, ite_true, eq_self] using h.1
      · simpa only [liftChi, if_neg ha, sub_zero, add_zero] using hx a
    · intro a
      by_cases ha : a = i
      · subst a; simpa only [liftChi, ite_true, eq_self] using h.2
      · simpa only [liftChi, if_neg ha, sub_zero, add_zero] using hy a

private theorem rows_hull {K I J : Type*} [Fintype I] (e : K ≃ I × J)
    (B : I → Set (J → ℤ)) (x : K → ℝ)
    (hx : ∀ i, (fun j => x (e.symm (i,j))) ∈ convexHull ℝ (IntEmbed (B i))) :
    x ∈ convexHull ℝ (IntEmbed (rowSet e B)) := by
  classical
  let v (i : I) (j : J) := x (e.symm (i,j))
  have H : v ∈ convexHull ℝ (Set.univ.pi (fun i => IntEmbed (B i))) :=
    mem_convexHull_pi (𝕜 := ℝ) (t := fun i => IntEmbed (B i)) (x := v) (fun i _ => hx i)
  obtain ⟨ι, _, w, z, hw, h1, hz, hm⟩ := mem_convexHull_iff_exists_fintype.mp H
  apply mem_convexHull_of_exists_fintype w (fun t k => z t (e k).1 (e k).2) hw h1
  · intro t
    choose m hB heq using fun i => hz t i (Set.mem_univ i)
    refine ⟨fun k => m (e k).1 (e k).2, ?_, ?_⟩
    · intro i
      simpa using hB i
    · ext k
      exact congrFun (heq (e k).1) (e k).2
  · ext k
    have H := congrFun (congrFun hm (e k).1) (e k).2
    simpa [v, Finset.sum_apply] using H

open StableFairRandom
private def sideCone (d : ℝ) : Set (Bool → ℤ) :=
  {w | (0 ≤ d → 0 ≤ w false + w true) ∧ (d ≤ 0 → w false + w true ≤ 0)}

private theorem side_exchange (d : ℝ) : MNatConvexSet (sideCone d) := by
  intro x hx y hy k hk
  change y k < x k at hk
  have hx' := hx
  have hy' := hy
  change (_ → _) ∧ (_ → _) at hx' hy'
  by_cases h : x (!k) < y (!k)
  · right
    refine ⟨!k,h,?_,?_⟩ <;> cases k <;> simpa [sideCone,CharVec,add_assoc] using
      (by first | exact hx | exact hy : _)
  · left
    cases k <;> simp only [Bool.not_false,Bool.not_true] at h <;>
      constructor <;> constructor <;> intro hs <;>
      simp [CharVec] <;> first | solve | have A := hx'.1 hs; have B := hy'.1 hs; omega
                                      | have A := hx'.2 hs; have B := hy'.2 hs; omega

private theorem side_hull (u v : ℝ) :
    (fun b : Bool => if b then v else u) ∈ convexHull ℝ (IntEmbed (sideCone (u+v))) := by
  classical
  let z (b : Bool) := if b then u+v else u
  let B (b : Bool) : Set ℝ := {((⌊z b⌋ : ℤ) : ℝ), ((⌈z b⌉ : ℤ) : ℝ)}
  have hz : z ∈ convexHull ℝ (Set.univ.pi B) := by
    apply mem_convexHull_pi
    intro b _
    rw [show B b = {((⌊z b⌋ : ℤ) : ℝ), ((⌈z b⌉ : ℤ) : ℝ)} from rfl,
      convexHull_pair,segment_eq_Icc ((Int.floor_le _).trans (Int.le_ceil _))]
    exact ⟨Int.floor_le _,Int.le_ceil _⟩
  obtain ⟨ι,_,w,p,hw,h1,hp,hz⟩ := mem_convexHull_iff_exists_fintype.mp hz
  apply mem_convexHull_of_exists_fintype w (fun t (b : Bool) => if b then p t true - p t false else p t false) hw h1
  · intro t
    have atom (b) : ∃ k : ℤ, (k = ⌊z b⌋ ∨ k = ⌈z b⌉) ∧ (k : ℝ) = p t b := by
      rcases hp t b (Set.mem_univ b) with h|h
      · exact ⟨_,Or.inl rfl,h.symm⟩
      · exact ⟨_,Or.inr rfl,h.symm⟩
    obtain ⟨m,_,hm⟩ := atom false
    obtain ⟨n,hn,he⟩ := atom true
    refine ⟨fun b => if b then n-m else m, ?_, ?_⟩
    · change (0 ≤ u+v → 0 ≤ m+(n-m)) ∧ (u+v ≤ 0 → m+(n-m) ≤ 0)
      rw [show m + (n-m) = n by omega]
      rcases hn with rfl|rfl <;> simp only [z,if_true,Bool.true_eq]
      · exact ⟨fun h => Int.floor_nonneg.mpr h,fun h => by exact_mod_cast (Int.floor_le _).trans h⟩
      · exact ⟨fun h => by exact_mod_cast h.trans (Int.le_ceil _),fun h => Int.ceil_nonpos.mpr h⟩
    · ext b
      cases b <;> simp [IntEmbed,intToReal,hm,he]
  · ext b
    have hL := congrFun hz false
    have hR := congrFun hz true
    simp [z,Finset.sum_apply] at hL hR
    cases b <;> simp [Finset.sum_apply,mul_sub,Finset.sum_sub_distrib,hL,hR]

private def negSet {E : Type*} (B : Set (E → ℤ)) : Set (E → ℤ) := {t | -t ∈ B}
private theorem neg_exchange {E : Type*} [DecidableEq E] (B : Set (E → ℤ))
    (hB : MNatConvexSet B) : MNatConvexSet (negSet B) := by
  intro x hx y hy a ha
  have HH := hB (-y) hy (-x) hx a (show -x a < -y a from neg_lt_neg ha)
  rcases HH with h|⟨j,hj,h₁,h₂⟩
  · left
    constructor
    · change _ ∈ B
      convert h.2 using 1
      congr 1
      ext w
      simp <;> ring
    · change _ ∈ B
      convert h.1 using 1
      congr 1
      ext w
      simp [sub_eq_add_neg,add_comm]
  · right
    refine ⟨j,show x j < y j from neg_lt_neg_iff.mp (show -y j < -x j from hj),?_,?_⟩
    · change _ ∈ B
      convert h₂ using 1
      congr 1
      ext w
      simp
      ring
    · change _ ∈ B
      convert h₁ using 1
      congr 1
      ext w
      simp
      ring

private theorem neg_hull {E : Type*} (B : Set (E → ℤ)) (x : E → ℝ)
    (hx : x ∈ convexHull ℝ (IntEmbed B)) : -x ∈ convexHull ℝ (IntEmbed (negSet B)) := by
  let L : (E → ℝ) →ₗ[ℝ] (E → ℝ) := -LinearMap.id
  have eq : L '' IntEmbed B ⊆ IntEmbed (negSet B) := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨-t,by simpa [negSet] using ht,by ext; simp [L]⟩
  apply convexHull_mono eq
  rw [← LinearMap.image_convexHull]
  exact ⟨x,hx,rfl⟩

private theorem align {E : Type*} [Fintype E] [DecidableEq E] (B C : Set (E → ℤ))
    (hB : MNatConvexSet B) (hC : MNatConvexSet C) (x y : E → ℝ)
    (hx : x ∈ convexHull ℝ (IntEmbed B)) (hy : y ∈ convexHull ℝ (IntEmbed C)) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (m n : ι → E → ℤ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, m i ∈ B ∧ n i ∈ C) ∧
      (∀ e, ∑ i, w i * (m i e : ℝ) = x e) ∧ (∀ e, ∑ i, w i * (n i e : ℝ) = y e) ∧
      ∀ i e, (x e ≤ y e → m i e ≤ n i e) ∧ (y e ≤ x e → n i e ≤ m i e) := by
  classical
  let F (b : Bool) := if b then negSet C else B
  let U := rowSet (Equiv.prodComm E Bool) F
  let G (e : E) := sideCone (x e - y e)
  let V := rowSet (Equiv.refl (E × Bool)) G
  let z (k : E × Bool) : ℝ := if k.2 then -y k.1 else x k.1
  have hu : MNatConvexSet U := rows_exchange _ _ (fun b => by cases b <;> simp [F,hB,neg_exchange C hC])
  have hv : MNatConvexSet V := rows_exchange _ _ (fun e => side_exchange _)
  have h₁ : z ∈ convexHull ℝ (IntEmbed U) := rows_hull _ _ _ (fun b => by
    cases b
    · exact hx
    · exact neg_hull C y hy)
  have h₂ : z ∈ convexHull ℝ (IntEmbed V) := rows_hull _ _ _ (fun e => by
    simpa [z,G,sub_eq_add_neg] using side_hull (x e) (-y e))
  have hh := theorem_2_2_mnat_intersection_hull U V hu hv
  have hz : z ∈ convexHull ℝ (IntEmbed (U ∩ V)) := hh ▸ And.intro h₁ h₂
  obtain ⟨ι,_,w,p,hw,h1,hp,hm⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose t ht he using hp
  refine ⟨ι,‹_›,w,(fun i e => t i (e,false)),(fun i e => -t i (e,true)),hw,h1,
    fun i => ⟨(ht i).1 false,(ht i).1 true⟩,?_,?_,?_⟩
  · intro e
    have H := congrFun hm (e,false)
    simpa [← he,Finset.sum_apply,z] using H
  · intro e
    have H := congrFun hm (e,true)
    simp [← he,Finset.sum_apply,z] at H
    simpa [Finset.sum_neg_distrib] using congrArg Neg.neg H
  · intro i e
    have H := (ht i).2 e
    change (0 ≤ x e - y e → 0 ≤ t i (e,false) + t i (e,true)) ∧
      (x e - y e ≤ 0 → t i (e,false) + t i (e,true) ≤ 0) at H
    dsimp only
    exact ⟨fun h => by have := H.2 (sub_nonpos.mpr h); omega,
      fun h => by have := H.1 (sub_nonneg.mpr h); omega⟩
open DiscreteConvex.MConvexSetsB ConstrainedTrading
open DiscreteConvex.MConvexFunctions (DomZ MNatExchangeAxiom LiftedFunction)
private def liftedSet {V : Type*} [Fintype V] (B : Set (V → ℤ)) :
    Set (Option V → ℤ) :=
  {x | x none = -∑ i, x (some i) ∧ (fun i => x (some i)) ∈ B}

private theorem lift_exchange {V : Type*} [Fintype V] [DecidableEq V] (B : Set (V → ℤ))
    (hne : B.Nonempty) (hb : MNatConvexSet B) : ExchangeAxiomB (liftedSet B) := by
  classical
  let f (x : V → ℤ) : WithTop ℝ := if x ∈ B then 0 else ⊤
  have dom : DomZ f = B := by ext t; by_cases h : t ∈ B <;> simp [DomZ, f, h]
  have ex : MNatExchangeAxiom f := by
    intro x hx y hy u hu
    rw [dom] at hx hy
    have chr (a b : V) : DiscreteConvex.MConvexFunctions.CharVec a b = CharVec a b := rfl
    have hxpos : y u < x u := (Finset.mem_filter.mp hu).2
    obtain h | ⟨v,hv,h₁,h₂⟩ := hb x hx y hy u hxpos
    · apply le_trans (min_le_left ..)
      simp only [chr, f, if_pos hx, if_pos hy, if_pos h.1, if_pos h.2, le_refl]
    · apply le_trans (min_le_right ..)
      have hv' : v ∈ DiscreteConvex.MConvexFunctions.SuppNeg x y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      apply (Finset.inf_le hv').trans
      simp only [chr, f, if_pos hx, if_pos hy, if_pos h₁, if_pos h₂, le_refl]
  have hm := (DiscreteConvex.MConvexFunctions.mnat_convex_iff_exchange_axiom f (dom ▸ hne)).2 ex
  have he (x) : x ∈ liftedSet B ↔ LiftedFunction f x ≠ ⊤ := by
    by_cases h : x none = -∑ i, x (some i) <;>
      by_cases hh : (fun i => x (some i)) ∈ B <;> simp [liftedSet, LiftedFunction, f, h, hh]
  intro x hx y hy u hu
  obtain ⟨v,hv,h⟩ := hm x ((he x).mp hx) y ((he y).mp hy) u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
  refine ⟨v, (Finset.mem_filter.mp hv).2, (he _).mpr ?_, (he _).mpr ?_⟩
  all_goals
    intro H
    change _ ≤ LiftedFunction f x + LiftedFunction f y at h
    simp only [DiscreteConvex.MConvexFunctions.CharVec, CharVec] at H h
    rw [H] at h
    simpa [(he x).mp hx, (he y).mp hy] using h

private def liftMap (V : Type*) [Fintype V] : (V → ℝ) →ₗ[ℝ] (Option V → ℝ) where
  toFun x := Option.elim' (-∑ i, x i) x
  map_add' x y := by ext k; cases k <;> simp [Option.elim',Finset.sum_add_distrib, add_comm]
  map_smul' a x := by ext k; cases k <;> simp [Option.elim',Finset.mul_sum]

private theorem embed_lift {V : Type*} [Fintype V] (B : Set (V → ℤ)) :
    IntEmbed (liftedSet B) = liftMap V '' IntEmbed B := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨fun i => (x (some i) : ℝ), ⟨_,hx.2,rfl⟩,?_⟩
    ext k
    cases k with
    | none => simpa [liftMap,Option.elim'] using (congrArg (fun n : ℤ => (n : ℝ)) hx.1).symm
    | some i => rfl
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨Option.elim' (-∑ i, x i) x, ⟨rfl,hx⟩,?_⟩
    ext k
    cases k <;> simp [liftMap,Option.elim']

open DiscreteConvex.MConvexFunctions (LiftedFunction)
private noncomputable def cost (r : WithBot ℝ) : WithTop ℝ :=
  WithBot.recBotCoe ⊤ (fun v : ℝ => ↑(-v)) r

private theorem cost_anti (x y : WithBot ℝ) : cost x ≤ cost y ↔ y ≤ x := by
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;> try simp [cost,WithBot.recBotCoe]
  rename_i a b
  change ((-a : ℝ) : WithTop ℝ) ≤ ((-b : ℝ) : WithTop ℝ) ↔ b ≤ a
  rw [WithTop.coe_le_coe,neg_le_neg_iff]
private theorem cost_add (x y : WithBot ℝ) : cost (x+y) = cost x + cost y := by
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;>
    try simp only [WithBot.bot_add,WithBot.add_bot,cost,WithBot.recBotCoe,WithTop.top_add,WithTop.add_top]
  rename_i a b
  change ((-(a+b) : ℝ) : WithTop ℝ) = ((-a : ℝ) : WithTop ℝ) + ((-b : ℝ) : WithTop ℝ)
  rw [← WithTop.coe_add]
  congr 1
  ring
private theorem cost_dom (x : WithBot ℝ) : cost x ≠ ⊤ ↔ x ≠ ⊥ := by
  induction x using WithBot.recBotCoe <;> simp [cost,WithBot.recBotCoe]

private theorem lift_val_exchange {E : Type*} [Fintype E] [DecidableEq E]
    (g : (E → ℤ) → WithBot ℝ) (h0 : g 0 ≠ ⊥) (hg : MNatConcave g) :
    DiscreteConvex.MConvexFunctions.MExchangeAxiom (LiftedFunction (fun x => cost (g x))) := by
  classical
  let f (x : E → ℤ) := cost (g x)
  apply (DiscreteConvex.MConvexFunctions.mnat_convex_iff_exchange_axiom f
    ⟨0,(cost_dom _).mpr h0⟩).2
  intro x hx y hy a ha
  have convertI {m n : E → ℤ} (h : g x + g y ≤ g m + g n) : f m + f n ≤ f x + f y := by
    change cost _ + cost _ ≤ cost _ + cost _
    rwa [← cost_add,← cost_add,cost_anti]
  rcases hg x y ((cost_dom _).mp hx) ((cost_dom _).mp hy) a (Finset.mem_filter.mp ha).2 with h|⟨b,hb,h⟩
  · exact (min_le_left ..).trans (convertI h)
  · apply (min_le_right ..).trans
    exact (Finset.inf_le (show b ∈ DiscreteConvex.MConvexFunctions.SuppNeg x y from Finset.mem_filter.mpr ⟨Finset.mem_univ b,hb⟩)).trans (convertI h)
private theorem finite_lower {E T : Type*} [Fintype T] (g : (E → ℤ) → WithBot ℝ)
    (t : T → E → ℤ) (w : T → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hd : ∀ i, g (t i) ≠ ⊥) :
    ((∑ i, w i * (g (t i)).unbotD 0 : ℝ) : EReal) ≤
      concaveExt g (fun e => ∑ i, w i * (t i e : ℝ)) := by
  classical
  let μ := Finsupp.equivFunOnFinite.symm w
  have hs (f : T → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) : μ.sum f = ∑ i, f i (w i) := by
    rw [Finsupp.sum_fintype _ _ hf]
    rfl
  have d : IsDistribution μ := ⟨hw,by rwa [hs _ (by simp)]⟩
  have H := expected_le μ d t g (fun i _ => hd i)
  have sm (f : T → ℝ) := hs (fun i r => r * f i) (by simp)
  simpa only [sm] using H

private theorem move_atom {E T : Type*} [Fintype E] [Fintype T] (g : (E → ℤ) → WithBot ℝ)
    (a : ℝ) (p x : E → ℝ) (t : T → E → ℤ) (w : T → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (ht : ∀ i, g (t i) = ↑(a + p ⬝ᵥ intToReal (t i))) (hm : ∀ e, ∑ i, w i * (t i e : ℝ) = x e)
    (i : T) (v : E → ℤ) (hv : g v ≠ ⊥) (s : ℝ) (hs : 0 ≤ s) (hsw : s ≤ w i) :
    (((a + p ⬝ᵥ x) + s * ((g v).unbotD 0 - (g (t i)).unbotD 0) : ℝ) : EReal) ≤
      concaveExt g (fun e => x e + s * ((v e : ℝ) - t i e)) := by
  classical
  let w' : Option T → ℝ := Option.elim' s (fun k => w k - if k = i then s else 0)
  let t' : Option T → E → ℤ := Option.elim' v t
  have sum (f : (E → ℤ) → ℝ) :
      ∑ k, w' k * f (t' k) = (∑ k, w k * f (t k)) + s * (f v - f (t i)) := by
    rw [Fintype.sum_option]
    simp only [w',t', Option.elim',sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  have hd : ∀ k, g (t' k) ≠ ⊥ := by
    intro k
    cases k with
    | none => exact hv
    | some k => exact ht k ▸ WithBot.coe_ne_bot
  have H := finite_lower g t' w' (by intro k; cases k with
                                     | none => exact hs
                                     | some k => by_cases h : k = i <;> simp [w',h,hw,hsw])
    (by simpa using (sum (fun _ => 1)).trans (by simpa using h1)) hd
  have mean (e) := sum (fun z => (z e : ℝ))
  simp only [hm] at mean
  have val := sum (fun z => (g z).unbotD 0)
  have base : (∑ k, w k * (g (t k)).unbotD 0) = a + p ⬝ᵥ x := by
    simp only [ht,WithBot.unbotD_coe]
    exact sum_affine Finset.univ w (fun k => intToReal (t k)) a p x h1 hm
  rw [base] at val
  simpa only [mean,val] using H
private theorem chi_lift {E : Type*} [DecidableEq E] (a : Option E) (e : E) :
    (CharVec a (some e) : ℝ) = chiOpt a e := by
  cases a with
  | none => simp [CharVec,chiOpt]
  | some i => by_cases h : e = i <;> simp [CharVec,chiOpt,h,Pi.single_eq_of_ne]

private theorem lift_contact {E : Type*} [Fintype E] [DecidableEq E] (B : Set (E → ℤ))
    (hB : MNatConvexSet B) (x : E → ℝ) (hx : x ∈ convexHull ℝ (IntEmbed B)) :
    MNatConvexSet (liftedSet B) ∧ liftMap E x ∈ convexHull ℝ (IntEmbed (liftedSet B)) := by
  have hn : B.Nonempty := by
    by_contra! h
    simp [h, IntEmbed] at hx
  refine ⟨fun m hm n hn' i hi => Or.inr (lift_exchange B hn hB m hm n hn' i hi),?_⟩
  rw [embed_lift,← LinearMap.image_convexHull]
  exact ⟨x,hx,rfl⟩

private theorem real_exchange {E : Type*} [Fintype E] [DecidableEq E]
    (q : ℕ) (g : (E → ℤ) → WithBot ℝ) (hb : DomInBox q g) (h0 : g 0 ≠ ⊥)
    (hg : MNatConcave g) (x y : E → ℝ) (hx : concaveExt g x ≠ ⊥) (hy : concaveExt g y ≠ ⊥)
    (a : Option E) (ha : liftMap E y a < liftMap E x a) :
    ∃ (b : Option E) (s U V d f : ℝ), liftMap E x b < liftMap E y b ∧ 0 < s ∧
      concaveExt g x = ↑U ∧ concaveExt g y = ↑V ∧ 0 ≤ d+f ∧ ∀ r, 0 ≤ r → r ≤ s →
      ((U+r*d : ℝ) : EReal) ≤ concaveExt g (x - r • (chiOpt a - chiOpt b)) ∧
      ((V+r*f : ℝ) : EReal) ≤ concaveExt g (y + r • (chiOpt a - chiOpt b)) := by
  classical
  obtain ⟨A,p,hp,hX⟩ := exists_contact q g hb x (mem_dom_hull g x hx)
  obtain ⟨Z,l,hl,hY⟩ := exists_contact q g hb y (mem_dom_hull g y hy)
  let B := {t | g t = ↑(A+p ⬝ᵥ intToReal t)}
  let C := {t | g t = ↑(Z+l ⬝ᵥ intToReal t)}
  obtain ⟨hB,hmB⟩ := lift_contact B (contact_exchange g hg A p hp) x hX
  obtain ⟨hC,hmC⟩ := lift_contact C (contact_exchange g hg Z l hl) y hY
  obtain ⟨T,_,w,m,n,hw,h1,hBC,hm,hn,hal⟩ := align _ _ hB hC _ _ hmB hmC
  have ex : ∃ i, 0 < w i ∧ n i a < m i a := by
    by_contra! h
    apply ha.not_ge
    rw [← hm,← hn]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : 0 < w i
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h i hi) (hw i)
    · simp [le_antisymm (le_of_not_gt hi) (hw i)]
  obtain ⟨i,hi,hia⟩ := ex
  let strip (t : Option E → ℤ) (j : E) := t (some j)
  let z := fun t => cost (g t)
  have start (t : Option E → ℤ) {S : Set (E → ℤ)} (ht : t ∈ liftedSet S) :
      LiftedFunction z t = cost (g (strip t)) := by simp [LiftedFunction,ht.1,strip,z]
  have mg (k) : g (strip (m k)) = ↑(A+p ⬝ᵥ intToReal (strip (m k))) := (hBC k).1.2
  have ng (k) : g (strip (n k)) = ↑(Z+l ⬝ᵥ intToReal (strip (n k))) := (hBC k).2.2
  have md : LiftedFunction z (m i) ≠ ⊤ := by rw [start _ (hBC i).1,cost_dom,mg]; simp
  have nd : LiftedFunction z (n i) ≠ ⊤ := by rw [start _ (hBC i).2,cost_dom,ng]; simp
  obtain ⟨b,hb',HH⟩ := lift_val_exchange g h0 hg _ md _ nd a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hia⟩)
  have hbb : m i b < n i b := (Finset.mem_filter.mp hb').2
  have hxy : liftMap E x b < liftMap E y b := lt_of_not_ge fun h => hbb.not_ge ((hal i b).2 h)
  let m' (j : Option E) := m i j - CharVec a j + CharVec b j
  let n' (j : Option E) := n i j + CharVec a j - CharVec b j
  change LiftedFunction z m' + LiftedFunction z n' ≤ LiftedFunction z (m i) + LiftedFunction z (n i) at HH
  have lift_ne (t : Option E → ℤ) (ht : LiftedFunction z t ≠ ⊤) :
      LiftedFunction z t = cost (g (strip t)) ∧ g (strip t) ≠ ⊥ := by
    by_cases h : t none = -∑ j, t (some j)
    · have eq : LiftedFunction z t = cost (g (strip t)) := by simp [LiftedFunction,h,strip,z]
      exact ⟨eq,(cost_dom _).mp (eq ▸ ht)⟩
    · simp [LiftedFunction,h] at ht
  have ⟨em,gm⟩ := lift_ne m' (by intro he; simp [he,md,nd] at HH)
  have ⟨en,gn⟩ := lift_ne n' (by intro he; simp [he,md,nd] at HH)
  rw [em,en,start _ (hBC i).1,start _ (hBC i).2,← cost_add,← cost_add,cost_anti] at HH
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp gm
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp gn
  rw [mg,ng,← hu,← hv,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at HH
  refine ⟨b,w i,_,_,(g (strip m')).unbotD 0 - (g (strip (m i))).unbotD 0,
    (g (strip n')).unbotD 0 - (g (strip (n i))).unbotD 0,hxy,hi,
    contact_exact g A p x hp hX,contact_exact g Z l y hl hY,?_,?_⟩
  · simp only [← hu,← hv,mg,ng,WithBot.unbotD_coe]
    linarith
  · intro r hr hrs
    have M := move_atom g A p x (fun k => strip (m k)) w hw h1 mg (fun e => hm (some e)) i
      (strip m') gm r hr hrs
    have N := move_atom g Z l y (fun k => strip (n k)) w hw h1 ng (fun e => hn (some e)) i
      (strip n') gn r hr hrs
    constructor
    · convert M using 2
      ext e
      simp [strip,m',chi_lift]
      ring <;> simp
    · convert N using 2
      ext e
      simp [strip,n',chi_lift]
      ring <;> simp
theorem solution {E : Type*} [Fintype E] [DecidableEq E]
    (q : ℕ) (g : (E → ℤ) → WithBot ℝ) (hb : DomInBox q g) (h0 : g 0 ≠ ⊥)
    (hg : MNatConcave g) (x y : E → ℝ) (hx : concaveExt g x ≠ ⊥) (hy : concaveExt g y ≠ ⊥)
    (a : Option E) (ha : (Option.elim' (-∑ e, y e) y) a < (Option.elim' (-∑ e, x e) x) a) :
    ∃ (b : Option E) (s U V d f : ℝ), (Option.elim' (-∑ e, x e) x) b < (Option.elim' (-∑ e, y e) y) b ∧ 0 < s ∧
      concaveExt g x = ↑U ∧ concaveExt g y = ↑V ∧ 0 ≤ d+f ∧ ∀ r, 0 ≤ r → r ≤ s →
      ((U+r*d : ℝ) : EReal) ≤ concaveExt g (x - r • (chiOpt a - chiOpt b)) ∧
      ((V+r*f : ℝ) : EReal) ≤ concaveExt g (y + r • (chiOpt a - chiOpt b)) := real_exchange q g hb h0 hg x y hx hy a ha
