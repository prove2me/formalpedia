-- Prove2me | solution 1 for StableFairRandom.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:48:26.065542+00:00
-- url     : https://prove2.me/submissions/49925d38-5514-4dbe-a6c0-7a7d377a9b73

import Definitions.hex_25.hex_b3.Def_DiscreteConvex_MConvexSetsB_IntEmbed
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0b.hex_15.Def_ConstrainedTrading_MNatConvexSet
import Theorems.hex_53.hex_fc.Thm_ConstrainedTrading_theorem_2_2_mnat_intersection_hull
import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave
import Definitions.hex_71.hex_64.Def_ConstrainedTrading_concaveExt
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_2e.hex_b5.Def_StableFairRandom_Lottery
open StableFairRandom ConstrainedTrading
open Matrix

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

private def tot {E : Type*} (x : E × Bool → ℤ) (i : E) := x (i,false) + x (i,true)
private def splitSet {E : Type*} (B : Set (E → ℤ)) : Set (E × Bool → ℤ) :=
  {x | 0 ≤ x ∧ tot x ∈ B}
private theorem split_exchange {E : Type*} [DecidableEq E] (B : Set (E → ℤ))
    (hB : MNatConvexSet B) : MNatConvexSet (splitSet B) := by
  classical
  intro x hx y hy k hk
  have xp : ∀ c, 0 ≤ x c := hx.1
  have yp : ∀ c, 0 ≤ y c := hy.1
  change y k < x k at hk
  have cx (k : E × Bool) (e : E) :
      CharVec k (e,false) + CharVec k (e,true) = CharVec k.1 e := by
    rcases k with ⟨i,b⟩
    cases b <;> by_cases h : e = i <;> simp [CharVec, h, Prod.ext_iff]
  have feasible (s t : E × Bool → ℤ) (a : E × Bool)
      (hg : t a < s a) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      0 ≤ (fun w => s w - CharVec a w) ∧ 0 ≤ (fun w => t w + CharVec a w) := by
    constructor <;> intro c <;> have h1 : 0 ≤ s c := hs c <;> have h2 : 0 ≤ t c := ht c <;>
      by_cases h : c = a <;> simp_all [CharVec] <;> omega
  have fx := feasible x y k hk hx.1 hy.1
  have xt : tot (fun w => x w - CharVec k w) = fun e => tot x e - CharVec k.1 e := by
    ext e
    dsimp [tot]
    linarith [cx k e]
  have yt : tot (fun w => y w + CharVec k w) = fun e => tot y e + CharVec k.1 e := by
    ext e
    dsimp [tot]
    linarith [cx k e]
  have swap (m : E × Bool) (hm : x m < y m)
      (h1 : (fun e => tot x e - CharVec k.1 e + CharVec m.1 e) ∈ B)
      (h2 : (fun e => tot y e + CharVec k.1 e - CharVec m.1 e) ∈ B) :
      ∃ v ∈ SuppNeg x y, (fun w => x w - CharVec k w + CharVec v w) ∈ splitSet B ∧
        (fun w => y w + CharVec k w - CharVec v w) ∈ splitSet B := by
    refine ⟨m, hm, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro w
      have h := fx.1 w
      have h' : 0 ≤ CharVec m w := by unfold CharVec; split <;> decide
      exact add_nonneg h h'
    · convert h1 using 1
      congr 1
      ext e
      dsimp [tot]
      linarith [cx k e, cx m e]
    · intro w
      have hh := (feasible y x m hm hy.1 hx.1).1 w
      have h' : 0 ≤ CharVec k w := by unfold CharVec; split <;> decide
      change 0 ≤ y w - CharVec m w at hh
      change 0 ≤ y w + CharVec k w - CharVec m w
      linarith
    · convert h2 using 1
      congr 1
      ext e
      dsimp [tot]
      linarith [cx k e, cx m e]
  obtain ⟨i,b⟩ := k
  by_cases h : x (i,!b) < y (i,!b)
  · right
    apply swap (i,!b) h
    · simpa using hx.2
    · simpa using hy.2
  have hh : tot y i < tot x i := by cases b <;> simp [tot] at * <;> omega
  rcases hB _ hx.2 _ hy.2 i hh with h0 | ⟨v,hv,h1,h2⟩
  · exact Or.inl ⟨⟨fx.1,xt ▸ h0.1⟩,⟨fx.2,yt ▸ h0.2⟩⟩
  · change tot x v < tot y v at hv
    have hd : x (v,false) < y (v,false) ∨ x (v,true) < y (v,true) := by dsimp [tot] at hv; omega
    exact Or.inr (hd.elim (fun h => swap (v,false) h h1 h2) (fun h => swap (v,true) h h1 h2))

private theorem box_hull {E : Type*} [Fintype E] (s : E → ℤ) (x : E → ℝ)
    (hx0 : 0 ≤ x) (hxs : ∀ e, x e ≤ (s e : ℝ)) :
    x ∈ convexHull ℝ (IntEmbed (Set.Icc 0 s)) := by
  classical
  let B (e : E) : Set ℝ := {0, (s e : ℝ)}
  have H : x ∈ convexHull ℝ (Set.univ.pi B) := by
    apply mem_convexHull_pi
    intro i _
    have hi : 0 ≤ (s i : ℝ) := (hx0 i).trans (hxs i)
    rw [show B i = {0, (s i : ℝ)} from rfl, convexHull_pair, segment_eq_Icc hi]
    exact ⟨hx0 i, hxs i⟩
  apply convexHull_mono _ H
  intro z hz
  let t (i : E) : ℤ := if z i = 0 then 0 else s i
  have eq (i : E) : (t i : ℝ) = z i := by
    rcases hz i (Set.mem_univ i) with h | h
    · simp [t, show z i = 0 from h]
    · by_cases hh : z i = 0
      · simp [t, hh]
      · simpa [t, hh] using (show z i = ↑(s i) from h).symm
  have hs (i) : 0 ≤ s i := by exact_mod_cast (show (0 : ℝ) ≤ (s i : ℝ) from (hx0 i).trans (hxs i))
  exact ⟨t, ⟨fun i => by dsimp [t]; split <;> simp [hs], fun i => by dsimp [t]; split <;> simp [hs]⟩, funext eq⟩

private theorem nonneg_box_exchange {E : Type*} [DecidableEq E] (s : E → ℤ) :
    MNatConvexSet (Set.Icc 0 s) := by
  intro x hx y hy u hu
  change y u < x u at hu
  left
  constructor <;> constructor <;> intro e <;>
    have h1 : 0 ≤ x e := hx.1 e <;> have h2 : 0 ≤ y e := hy.1 e <;>
    have h3 := hx.2 e <;> have h4 := hy.2 e <;>
    by_cases he : e = u <;> simp_all [CharVec] <;> omega
open StableFairRandom
private def pairVec {E α : Type*} (u v : E → α) (k : E × Bool) := if k.2 then v k.1 else u k.1
private theorem split_hull {E : Type*} [Fintype E] (B : Set (E → ℤ))
    (hb : ∀ t ∈ B, 0 ≤ t) (x z : E → ℝ) (hx : x ∈ convexHull ℝ (IntEmbed B))
    (hz : 0 ≤ z) (hzx : z ≤ x) :
    pairVec z (x-z) ∈ convexHull ℝ (IntEmbed (splitSet B)) := by
  classical
  let r (i : E) := z i / x i
  have hx0 := hz.trans hzx
  have hr (i) : 0 ≤ r i ∧ r i ≤ 1 := by
    refine ⟨div_nonneg (hz i) (hx0 i), ?_⟩
    by_cases he : x i = 0
    · simp [r,he]
    · exact (div_le_one (lt_of_le_of_ne (hx0 i) (Ne.symm he))).mpr (hzx i)
  have hrx (i) : r i * x i = z i := by
    by_cases he : x i = 0
    · have H := hzx i
      have hh := hz i
      simp_all [r]
      linarith
    · exact div_mul_cancel₀ _ he
  let L (u : E → ℝ) := pairVec (fun i => r i * u i) (fun i => (1-r i)*u i)
  have inner (s : E → ℤ) (hs : s ∈ B) : L (intToReal s) ∈ convexHull ℝ (IntEmbed (splitSet B)) := by
    let y (i : E) := r i * (s i : ℝ)
    have hs0 (i) : (0 : ℝ) ≤ (s i : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ s i from hb s hs i)
    have H := box_hull s y (fun i => mul_nonneg (hr i).1 (hs0 i))
      (fun i => mul_le_of_le_one_left (hs0 i) (hr i).2)
    obtain ⟨ι, _, w, v, hw, h1, hv, hm⟩ := mem_convexHull_iff_exists_fintype.mp H
    choose t ht he using hv
    let P (i : ι) := pairVec (t i) (s - t i)
    have hP (i : ι) : P i ∈ splitSet B := by
      constructor
      · rintro ⟨j,b⟩
        cases b
        · exact (ht i).1 j
        · exact sub_nonneg.mpr ((ht i).2 j)
      · change tot (P i) ∈ B
        rw [show tot (P i) = s by ext e; simp [tot,P,pairVec]]
        exact hs
    apply mem_convexHull_of_exists_fintype (s := IntEmbed (splitSet B)) w (fun i => intToReal (P i)) hw h1
      (fun i => ⟨_,hP i,rfl⟩)
    ext ⟨e,b⟩
    have H (i) : (t i e : ℝ) = v i e := congrFun (he i) e
    have HH : ∑ i, w i * (t i e : ℝ) = r e * (s e : ℝ) := by
      simpa [H,y,Finset.sum_apply] using congrFun hm e
    cases b
    · simpa [L,P,intToReal,pairVec,Finset.sum_apply] using HH
    · simp only [L,P,intToReal,pairVec,ite_true,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,Int.cast_sub,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h1,one_mul,HH]
      ring
  obtain ⟨ι,_,w,v,hw,h1,hv,hm⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose t ht he using hv
  have hsum : ∑ i, w i • L (intToReal (t i)) = pairVec z (x-z) := by
    ext ⟨e,b⟩
    have H (i) : intToReal (t i) e = v i e := congrFun (he i) e
    have HH : ∑ i, w i * v i e = x e := by simpa [Finset.sum_apply] using congrFun hm e
    cases b <;> simp only [L,pairVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ite_false,
      Bool.false_eq_true,ite_true,H,Pi.sub_apply] <;>
      simp_rw [mul_left_comm (w _) _ (v _ e)] <;> rw [← Finset.mul_sum,HH] <;> linarith [hrx e]
  rw [← hsum]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) h1 (fun i _ => inner (t i) (ht i))

theorem solution {E : Type*} [Fintype E] [DecidableEq E] (q : ℕ) (hq : 0 < q)
    (f g : (E → ℤ) → WithBot ℝ) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : MNatConcave f) (hg : MNatConcave g) (hfQ : DomInBox q f) (hgQ : DomInBox q g)
    (z x : E → ℝ) (hz0 : 0 ≤ z) (hzx : z ≤ x) (hxq : x ≤ fun _ => (q : ℝ))
    (hzf : z ∈ convDom f) (hxg : x ∈ convDom g) :
    ∃ lam : ((E → ℤ) × (E → ℤ)) →₀ ℝ, IsDistribution lam ∧
      (∀ ps ∈ lam.support, f ps.1 ≠ ⊥ ∧ g ps.2 ≠ ⊥ ∧ ps.1 ≤ ps.2) ∧
      (∀ e, (lam.sum fun ps w => w * (ps.1 e : ℝ)) = z e) ∧
      (∀ e, (lam.sum fun ps w => w * (ps.2 e : ℝ)) = x e) ∧
      lotteryValue (fun ps : (E → ℤ) × (E → ℤ) => f ps.1) lam = concaveExt f z ∧
      lotteryValue (fun ps : (E → ℤ) × (E → ℤ) => g ps.2) lam = concaveExt g x := by
  classical
  obtain ⟨a,p,hmF,hF⟩ := exists_contact q f hfQ z hzf
  obtain ⟨b,r,hmG,hG⟩ := exists_contact q g hgQ x hxg
  let F := {t | f t = ↑(a + p ⬝ᵥ intToReal t)}
  let G := {t | g t = ↑(b + r ⬝ᵥ intToReal t)}
  let U : E → ℤ := fun _ => q
  let B (c : Bool) := if c then Set.Icc 0 U else F
  let e := Equiv.prodComm E Bool
  let D := rowSet e B ∩ splitSet G
  have hgbox (s) (hs : s ∈ G) := hgQ s (hs ▸ WithBot.coe_ne_bot)
  have hb (c : Bool) : MNatConvexSet (B c) := by
    cases c
    · exact contact_exchange _ hf a p hmF
    · exact nonneg_box_exchange U
  have hh : pairVec z (x-z) ∈ convexHull ℝ (IntEmbed D) := by
    rw [show D = rowSet e B ∩ splitSet G from rfl, theorem_2_2_mnat_intersection_hull _ _
      (rows_exchange e B hb) (split_exchange G (contact_exchange g hg b r hmG))]
    refine ⟨rows_hull e B _ ?_, split_hull G (fun s hs i => (hgbox s hs i).1) x z hG hz0 hzx⟩
    intro c
    cases c
    · exact hF
    · apply box_hull U (x-z) (sub_nonneg.mpr hzx)
      intro i
      have h := hxq i
      have h' := hz0 i
      change x i ≤ (q : ℝ) at h
      change 0 ≤ z i at h'
      change x i - z i ≤ ((q : ℤ) : ℝ)
      push_cast
      linarith
  let P (t : E × Bool → ℤ) := fun i => t (i,false)
  let Good := {ps : (E → ℤ) × (E → ℤ) | ps.1 ∈ F ∧ ps.2 ∈ G ∧ ps.1 ≤ ps.2}
  let Z (ps : (E → ℤ) × (E → ℤ)) := pairVec (intToReal ps.1) (intToReal (ps.2-ps.1))
  have HH : pairVec z (x-z) ∈ convexHull ℝ (Z '' Good) := by
    apply convexHull_mono _ hh
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨(P t, tot t), ⟨ht.1 false,ht.2.2,fun i => le_add_of_nonneg_right (ht.2.1 (i,true))⟩, ?_⟩
    ext ⟨i,c⟩
    cases c <;> simp [P,tot,Z,pairVec,intToReal]
  obtain ⟨μ,hμ,hS,H⟩ := hull_lottery Good Z (pairVec z (x-z)) HH
  have hp (i : E) : μ.sum (fun t l => l * (t.1 i : ℝ)) = z i := H (i,false)
  have hs (i : E) : μ.sum (fun t l => l * (t.2 i : ℝ)) = x i := by
    have h := H (i,true)
    simp only [Z,pairVec,intToReal,ite_true,Pi.sub_apply,Int.cast_sub,mul_sub,Finsupp.sum,Finset.sum_sub_distrib] at h
    have h' := hp i
    unfold Finsupp.sum at h' ⊢
    linarith
  exact ⟨μ,hμ,fun t ht => ⟨(hS t ht).1 ▸ WithBot.coe_ne_bot,
    (hS t ht).2.1 ▸ WithBot.coe_ne_bot,(hS t ht).2.2⟩,hp,hs,
    contact_value f a p z hmF μ hμ Prod.fst hp (fun t ht => (hS t ht).1),
    contact_value g b r x hmG μ hμ Prod.snd hs (fun t ht => (hS t ht).2.1)⟩
