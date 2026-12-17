-- Prove2me | solution 1 for DownstreamSwap.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:22:34.822858+00:00
-- url     : https://prove2.me/submissions/de56e9d8-f2f0-4187-a640-041e1db5ae0b

import Definitions.hex_d5.hex_16.Def_DownstreamSwap_Partitions
import Theorems.hex_7e.hex_ad.Thm_UnderstandingML_vcDim_homHalfspaces
open DownstreamSwap Finset

private lemma relation {I : Type*} [Fintype I] {d : ℕ} {C : Set (Fin d → ℝ)}
    (hc : Convex ℝ C) {f : (Fin d → ℝ) → ℝ} (hf : IsAffineOn C f)
    (x : I → Fin d → ℝ) (hx : ∀ i, x i ∈ C) (w : I → ℝ)
    (hw : ∑ i, w i = 0) (hwx : ∑ i, w i • x i = 0) :
    ∑ i, w i * f (x i) = 0 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    let M := ‖w‖+1
    have hm : 0 < M := by dsimp [M]; positivity
    have hp (i) : 0 < w i + M := by
      have hh := norm_le_pi_norm w i
      rw [Real.norm_eq_abs] at hh
      dsimp [M]
      linarith [neg_le_abs (w i)]
    have hcombo : ∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
        f (a • x + b • y) = a • f x + b • f y := by
      intro x hx y hy a b ha hb hab
      simpa [show 1-a=b by linarith, smul_eq_mul] using hf x hx y hy a ha (by linarith)
    have cv : ConvexOn ℝ C f := ⟨hc, fun _ hx _ hy _ _ ha hb hab => (hcombo _ hx _ hy _ _ ha hb hab).le⟩
    have cc : ConcaveOn ℝ C f := ⟨hc, fun _ hx _ hy _ _ ha hb hab => (hcombo _ hx _ hy _ _ ha hb hab).ge⟩
    have mean (z : I → ℝ) (hz : ∀ i, 0 < z i) :=
      le_antisymm (cv.map_centerMass_le (fun i _ => (hz i).le)
        (sum_pos (fun i _ => hz i) univ_nonempty) (fun i _ => hx i))
        (cc.le_map_centerMass (fun i _ => (hz i).le)
        (sum_pos (fun i _ => hz i) univ_nonempty) (fun i _ => hx i))
    have eqm := mean _ hp
    have eqm' := mean (fun _ => M) (fun _ => hm)
    simp only [centerMass, add_smul, sum_add_distrib, hw, hwx, zero_add, Function.comp_apply,
      smul_eq_mul, add_mul] at eqm eqm'
    have hsum : (∑ _ : I, M) ≠ 0 := ne_of_gt (sum_pos (fun _ _ => hm) univ_nonempty)
    rw [eqm'] at eqm
    apply (mul_eq_zero.mp ?_).resolve_left (inv_ne_zero hsum)
    linear_combination -eqm

private lemma coefficients {I : Type*} [Fintype I] {d : ℕ} {C : Set (Fin d → ℝ)}
    (hc : Convex ℝ C) {f : (Fin d → ℝ) → ℝ} (hf : IsAffineOn C f)
    (x : I → Fin d → ℝ) (hx : ∀ i, x i ∈ C) :
    ∃ c : Fin (d+1) → ℝ, ∀ i, ∑ j, c j * (Fin.cons (α := fun _ => ℝ) 1 (x i) j) = f (x i) := by
  classical
  let form (v : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ := ∑ i, v i • LinearMap.proj i
  have ev (v w : I → ℝ) : form v w = ∑ i, w i * v i := by
    simp [form, LinearMap.sum_apply, mul_comm]
  let L (j : Fin (d+1)) := form (fun i => Fin.cons (α := fun _ => ℝ) 1 (x i) j)
  let K := form (fun i => f (x i))
  have hker : ⨅ j, LinearMap.ker (L j) ≤ LinearMap.ker K := by
    intro w hw
    have h (j) := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw j)
    change form _ w = 0
    rw [ev]
    apply relation hc hf x hx w
    · simpa [L, ev] using h 0
    · ext j
      simpa [L, ev, Finset.sum_apply] using h j.succ
  obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (mem_span_of_iInf_ker_le_ker hker)
  refine ⟨c, fun i => ?_⟩
  have h := LinearMap.congr_fun he (Pi.single i 1)
  simpa [L,K,LinearMap.sum_apply,ev,Pi.single_apply] using h

private lemma chooseSum (m r : ℕ) :
    ∑ i ∈ range (r+1), m.choose i ≤ (m+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, pow_succ]
    have h : m.choose (r+1) ≤ (m+1)^r*m := calc
      _ ≤ m^(r+1) := Nat.choose_le_pow _ _
      _ ≤ _ := by rw [pow_succ]; gcongr <;> omega
    rw [Nat.mul_add, Nat.mul_one]
    omega

private lemma traceCard {X Z : Type*} [Fintype X] (f : X → Z)
    (H : Set (Z → Bool)) (A : Finset (Finset X)) (r : ℕ)
    (hA : ∀ U ∈ A, ∃ h ∈ H, ∀ x, x ∈ U ↔ h (f x) = true)
    (hr : UnderstandingML.vcDim H ≤ r) :
    A.card ≤ ∑ i ∈ range (r+1), (Fintype.card X).choose i := by
  classical
  have hs (S : Finset X) (hS : A.Shatters S) : S.card ≤ r := by
    have hinj : Set.InjOn f S := by
      intro x hx y hy hxy
      obtain ⟨U,hU,he⟩ := hS.exists_inter_eq_singleton hx
      obtain ⟨h,-,hh⟩ := hA U hU
      have hxU : x ∈ U := (mem_inter.mp (he ▸ mem_singleton_self x)).2
      have hyU := (hh y).2 (hxy ▸ (hh x).1 hxU)
      exact (mem_singleton.mp (he ▸ (mem_inter.mpr ⟨hy,hyU⟩ : y ∈ S ∩ U))).symm
    have hsh : UnderstandingML.Shatters H (S.image f) := by
      intro g
      let V := S.attach.filter (fun (x : S) => g ⟨f x,mem_image_of_mem _ x.property⟩ = true)
      obtain ⟨U,hU,he⟩ := hS (t := V.image Subtype.val) (by
        intro x hx; obtain ⟨v,-,rfl⟩ := mem_image.mp hx; exact v.property)
      obtain ⟨h,hh,hmem⟩ := hA U hU
      refine ⟨h,hh,?_⟩
      rintro ⟨z,hz⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      apply Bool.eq_iff_iff.mpr
      rw [← hmem]
      have hiff : x ∈ U ↔ x ∈ V.image Subtype.val := by rw [← he, mem_inter]; simp [hx]
      rw [hiff]
      constructor
      · intro hv
        obtain ⟨⟨v,hv⟩,hh,rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp hh).2
      · intro hg
        exact mem_image.mpr ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_attach _ _,hg⟩,rfl⟩
    have hh : ((S.image f).card : ℕ∞) ≤ UnderstandingML.vcDim H :=
      le_iSup_of_le (S.image f) (le_iSup_of_le hsh le_rfl)
    rw [card_image_of_injOn hinj] at hh
    exact_mod_cast hh.trans hr
  have hvc : A.vcDim ≤ r := Finset.sup_le fun S hS => hs S (mem_shatterer.mp hS)
  refine A.card_le_card_shatterer.trans (A.card_shatterer_le_sum_vcDim.trans ?_)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi; exact mem_range.mpr (by have := mem_Iic.mp hi; omega)
  · simp

private lemma response_max {A : Type*} [Fintype A] [Nonempty A] [LinearOrder A] {d : ℕ} (u : A → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (a : A) : u a x ≤ u (br u x) x := by
  classical
  have h : br u x ∈ univ.filter (fun b => ∀ c, u c x ≤ u b x) := min'_mem _ _
  exact (mem_filter.mp h).2 a

private lemma response_strict {A : Type*} [Fintype A] [Nonempty A] [LinearOrder A] {d : ℕ} (u : A → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (a : A) (ha : a < br u x) : u a x < u (br u x) x := by
  classical
  apply lt_of_not_ge
  intro h
  apply (not_le_of_gt ha)
  unfold br
  exact Finset.min'_le _ a (mem_filter.mpr ⟨mem_univ _,fun c => (response_max u x c).trans h⟩)

theorem solution (d k : ℕ) [NeZero k] (C : Set (Fin d → ℝ)) (hconv : Convex ℝ C)
    (hcomp : IsCompact C) (hcube : C ⊆ cube d) (Cε : Finset (Fin d → ℝ))
    (hsub : (↑Cε : Set (Fin d → ℝ)) ⊆ C) :
    (realizablePartitions C Cε k).card ≤
        ∑ i ∈ Finset.range (k * (d + 1) + 1), Nat.choose (Nat.choose k 2 * Cε.card) i ∧
      (1 ≤ Cε.card →
        ∑ i ∈ Finset.range (k * (d + 1) + 1), Nat.choose (Nat.choose k 2 * Cε.card) i ≤
          (Cε.card * k ^ 2) ^ (k * (d + 1))) := by
  classical
  let R := realizablePartitions C Cε k
  let pairs := (univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)
  let X := pairs × Cε
  have hxcard : Fintype.card X = (k.choose 2) * Cε.card := by
    rw [show Fintype.card X = pairs.card * Cε.card by rw [Fintype.card_prod]; simp only [Fintype.card_coe]]
    congr 1
    exact (Fintype.card_product_filter_lt (α := Fin k)).trans (by simp)
  let feat (x : X) : UnderstandingML.Vec (k*(d+1)) := WithLp.toLp 2
    (fun j => let ij := finProdFinEquiv.symm j
              let v := Fin.cons (α := fun _ => ℝ) 1 x.2.val ij.2
              (if ij.1 = x.1.val.2 then v else 0) - (if ij.1 = x.1.val.1 then v else 0))
  have wit (r : R) := (Finset.mem_filter.mp r.property).2
  let u (r : R) := (wit r).choose
  have hu (r : R) : IsUtility C (u r) ∧ ∀ x : Cε, r.val x = br (u r) x.val :=
    (wit r).choose_spec
  let trace (r : R) := univ.filter fun x : X => u r x.1.val.1 x.2.val < u r x.1.val.2 x.2.val
  have inj : Function.Injective trace := by
    intro r q he
    apply Subtype.ext
    funext y
    have imp (r q : R) (he : trace r = trace q) : ¬ r.val y < q.val y := by
      intro h
      let p : pairs := ⟨(r.val y,q.val y),mem_filter.mpr ⟨mem_univ _,h⟩⟩
      have hm : (p,y) ∈ trace q := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        change u q (r.val y) y.val < u q (q.val y) y.val
        rw [(hu q).2 y]
        exact response_strict _ _ _ ((hu q).2 y ▸ h)
      rw [← he] at hm
      have hn := (mem_filter.mp hm).2
      change u r (r.val y) y.val < u r (q.val y) y.val at hn
      rw [(hu r).2 y] at hn
      exact (not_lt_of_ge (response_max _ _ _)) hn
    exact le_antisymm (le_of_not_gt (imp q r he.symm)) (le_of_not_gt (imp r q he))
  let A := univ.image trace
  have hA (U) (hh : U ∈ A) :
      ∃ h ∈ UnderstandingML.homHalfspaces (k*(d+1)), ∀ x, x ∈ U ↔ h (feat x) = true := by
    obtain ⟨r,-,rfl⟩ := mem_image.mp hh
    choose c hh using fun a => coefficients hconv ((hu r).1 a).1
      (fun z : Cε => z.val) (fun z => hsub z.property)
    let w : UnderstandingML.Vec (k*(d+1)) := WithLp.toLp 2
      (fun j => c (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
    refine ⟨UnderstandingML.halfspace w 0, ⟨w,rfl⟩,?_⟩
    intro x
    simp only [trace, mem_filter, mem_univ, true_and, UnderstandingML.halfspace,
      decide_eq_true_eq, add_zero, PiLp.inner_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp only [w, feat, PiLp.toLp_apply, Equiv.symm_apply_apply, RCLike.inner_apply,
      conj_trivial, sub_mul, sum_sub_distrib, Fintype.sum_prod_type]
    simp [ite_mul, mul_comm, ← hh, sub_pos]
  have hc := traceCard feat _ A (k*(d+1)) hA (UnderstandingML.vcDim_homHalfspaces _).le
  have he : A.card = R.card := by simp [A, card_image_of_injective _ inj]
  constructor
  · simpa [he, hxcard, R] using hc
  · intro hn
    apply (chooseSum _ _).trans
    apply Nat.pow_le_pow_left
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
    rw [Nat.choose_two_right]
    have hle : k*(k-1)/2 ≤ k*(k-1) := Nat.div_le_self _ _
    have heq : k-1+1=k := by omega
    nlinarith [Nat.mul_le_mul_right Cε.card hle, Nat.mul_le_mul hn hk,
      congrArg (fun a : ℕ => Cε.card*k*a) heq]
