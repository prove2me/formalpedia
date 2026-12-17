-- Prove2me | solution 1 for TargetingNoTransfers.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:22:37.26285+00:00
-- url     : https://prove2.me/submissions/f2d02901-ce55-46b3-a1fd-6e49a986439e

import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace

open TargetingNoTransfers Set
private abbrev V (N : ℕ) := Fin N → ℝ
private def mass {N} (x : V N) := ∑ i, x i
private noncomputable def normPt {N} (x : V N) := mk (fun i => x i / mass x)
private noncomputable def W {N} (u : Pt N → ℝ) (x : V N) := mass x * u (normPt x)

private lemma mass_nonneg {N} {x : V N} (hx : 0 ≤ x) : 0 ≤ mass x :=
  Finset.sum_nonneg (fun i _ => hx i)

private lemma mass_eq_zero {N} {x : V N} (hx : 0 ≤ x) (h : mass x = 0) : x = 0 := by
  funext i
  apply le_antisymm _ (hx i)
  exact (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)).trans_eq h

private lemma normalSimplex {N} {x : V N} (hx : 0 ≤ x) (h : 0 < mass x) :
    normPt x ∈ simplex N := by
  refine ⟨fun i => div_nonneg (hx i) h.le, ?_⟩
  change ∑ i, x i / mass x = 1
  rw [← Finset.sum_div, ← mass, div_self h.ne']

private lemma w_on {N} (u : Pt N → ℝ) (x : Pt N) (hx : x ∈ simplex N) :
    W u x.ofLp = u x := by
  have hm : mass x.ofLp = 1 := hx.2
  have eqv : normPt x.ofLp = x := by ext i; change x i / mass x.ofLp = x i; rw [hm,div_one]
  rw [W,hm,one_mul,eqv]

private lemma w_smul {N} (u : Pt N → ℝ) (x : V N) (a : ℝ) :
    W u (a • x) = a * W u x := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [W,mass]
  have hm : mass (a • x) = a * mass x := by simp [mass,Finset.mul_sum]
  have hn : normPt (a • x) = normPt x := by
    ext i
    change a*x i / mass (a • x) = x i / mass x
    rw [hm,mul_div_mul_left _ _ ha]
  rw [W,hm,hn,W,mul_assoc]

private lemma w_add {N} {u : Pt N → ℝ} (hu : ConvexOn ℝ (simplex N) u)
    (x y : V N) (hx : 0 ≤ x) (hy : 0 ≤ y) : W u (x+y) ≤ W u x + W u y := by
  rcases (mass_nonneg hx).eq_or_lt with h|h
  · have := mass_eq_zero hx h.symm; subst x; simp [W,mass]
  rcases (mass_nonneg hy).eq_or_lt with k|k
  · have := mass_eq_zero hy k.symm; subst y; simp [W,mass]
  have hh := add_pos h k
  have hm : mass (x+y) = mass x + mass y := Finset.sum_add_distrib
  let a := mass x / (mass x + mass y)
  let b := mass y / (mass x + mass y)
  have hab : a+b=1 := by dsimp [a,b]; rw [← add_div,div_self hh.ne']
  have hc := hu.2 (normalSimplex hx h) (normalSimplex hy k)
    (div_nonneg h.le hh.le) (div_nonneg k.le hh.le) hab
  have he : a • normPt x + b • normPt y = normPt (x+y) := by
    ext i
    change a*(x i / mass x) + b*(y i / mass y) = (x i+y i) / mass (x+y)
    rw [hm]; dsimp [a,b]; field_simp <;> ring
  change u (a • normPt x + b • normPt y) ≤ a*u (normPt x)+b*u (normPt y) at hc
  rw [he] at hc
  simp only [W,hm]
  calc
    _ ≤ (mass x + mass y)*(a*u (normPt x)+b*u (normPt y)) := mul_le_mul_of_nonneg_left hc hh.le
    _ = _ := by dsimp [a,b]; field_simp <;> ring

private lemma w_convex {N} {u : Pt N → ℝ} (hu : ConvexOn ℝ (simplex N) u) :
    ConvexOn ℝ (Ici (0 : V N)) (W u) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb _
  simpa only [w_smul,smul_eq_mul] using w_add hu (a • x) (b • y)
    (smul_nonneg ha hx) (smul_nonneg hb hy)

private def corner {N} (y : V N) (s : Finset (Fin N)) : V N :=
  fun i => if i ∈ s then y i else 0

private noncomputable def hull {N} (u : Pt N → ℝ) (y : V N) :=
  ⨆ s : Finset (Fin N), W u (corner y s)

private lemma under_hull {N} {u : Pt N → ℝ} (hu : ConvexOn ℝ (simplex N) u)
    {x y : V N} (hx : 0 ≤ x) (hxy : x ≤ y) : W u x ≤ hull u y := by
  classical
  let v := univ.pi (fun i : Fin N => ({0,y i} : Set ℝ))
  have hin : x ∈ convexHull ℝ v := by
    rw [show v = _ from rfl, convexHull_pi]
    intro i _
    change x i ∈ convexHull ℝ {0,y i}
    rw [convexHull_pair,segment_eq_Icc (show (0 : ℝ) ≤ y i from (hx i).trans (hxy i))]
    exact ⟨hx i,hxy i⟩
  have hv {z : V N} (hz : z ∈ v) (i) : z i = 0 ∨ z i = y i := hz i trivial
  obtain ⟨z,hz,hxz⟩ := (w_convex hu).exists_ge_of_mem_convexHull (t := v)
    (fun z hz i => (hv hz i).elim (fun h => h.ge) (fun h => h ▸ (hx i).trans (hxy i))) hin
  let s := Finset.univ.filter (fun i => z i = y i)
  have he : z = corner y s := by
    funext i
    by_cases h : z i = y i
    · simp [corner,s,h]
    · simpa [corner,s,h] using (hv hz i).resolve_right h
  rw [he] at hxz
  exact hxz.trans (le_ciSup (Finite.bddAbove_range (fun t => W u (corner y t))) s)

private lemma corner_le {N} {x : V N} (hx : 0 ≤ x) (s : Finset (Fin N)) :
    0 ≤ corner x s ∧ corner x s ≤ x := by
  constructor
  · intro i; change 0 ≤ ite _ _ _; split <;> first | exact hx i | exact le_rfl
  · intro i; change ite _ _ _ ≤ x i; split <;> first | exact hx i | exact le_rfl

private lemma hull_mono {N} {u : Pt N → ℝ} (hu : ConvexOn ℝ (simplex N) u)
    {x y : V N} (hx : 0 ≤ x) (hxy : x ≤ y) : hull u x ≤ hull u y :=
  ciSup_le fun s => under_hull hu (corner_le hx s).1 ((corner_le hx s).2.trans hxy)

private lemma hull_scale {N} (u : Pt N → ℝ) (y : V N) {a : ℝ} (ha : 0 ≤ a) :
    hull u (a • y) = a * hull u y := by
  have hc (s : Finset (Fin N)) : corner (a • y) s = a • corner y s := by
    ext i; by_cases h : i ∈ s <;> simp [corner,h]
  simp only [hull,hc,w_smul]
  rw [Real.mul_iSup_of_nonneg ha]

private lemma hull_add {N} {u : Pt N → ℝ} (hu : ConvexOn ℝ (simplex N) u)
    {x y : V N} (hx : 0 ≤ x) (hy : 0 ≤ y) : hull u (x+y) ≤ hull u x + hull u y := by
  apply ciSup_le; intro s
  have e : corner (x+y) s = corner x s + corner y s := by
    ext i; by_cases h : i ∈ s <;> simp [corner,h]
  rw [e]
  exact (w_add hu _ _ (corner_le hx s).1 (corner_le hy s).1).trans (add_le_add
    (le_ciSup (Finite.bddAbove_range (fun t => W u (corner x t))) s) (le_ciSup (Finite.bddAbove_range (fun t => W u (corner y t))) s))

private def posv {N} (y : V N) : V N := fun i => max (y i) 0

private lemma hull_cont {N} {u : Pt N → ℝ} (hu : ConvexOn ℝ (simplex N) u) :
    Continuous (fun y : V N => hull u (posv y)) := by
  have hc : ConvexOn ℝ univ (fun y : V N => hull u (posv y)) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb _
    have hn (z : V N) : 0 ≤ posv z := fun _ => le_max_right _ _
    have hab : posv (a • x + b • y) ≤ a • posv x + b • posv y := by
      intro i
      change max (a*x i+b*y i) 0 ≤ a*max (x i) 0 + b*max (y i) 0
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) (add_nonneg
          (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    exact (hull_mono hu (hn _) hab).trans ((hull_add hu (smul_nonneg ha (hn x))
      (smul_nonneg hb (hn y))).trans_eq (by rw [hull_scale u _ ha,hull_scale u _ hb]; rfl))
  exact continuousOn_univ.mp (hc.continuousOn isOpen_univ)

private lemma corner_bound {N : ℕ} [Nonempty (Fin N)] {u : Pt N → ℝ} (hu : InK u)
    {δ : ℝ} (hd : 0 ≤ δ) (hap : ∀ i, ∀ p ∈ Rset i, Bop i u p ≤ δ)
    {θ : Pt N} (hθ : θ ∈ simplex N) (s : Finset (Fin N)) :
    W u (corner θ.ofLp s) ≤ u θ + (N:ℝ)*δ := by
  classical
  let z := corner θ.ofLp s
  have ⟨hz,hzθ⟩ := corner_le (show 0 ≤ θ.ofLp from hθ.1) s
  rcases (mass_nonneg hz).eq_or_lt with hm|hm
  · change mass z * _ ≤ _
    rw [← hm,zero_mul]
    exact add_nonneg (hu.2.1 θ hθ) (by positivity)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image z Finset.univ_nonempty
  have hsum : mass z ≤ (N:ℝ)*z i := by
    simpa [mass] using Finset.sum_le_sum (fun j (hj : j ∈ Finset.univ) => hi j hj)
  have hzi : 0 < z i := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N) hn
    linarith only [this,hsum,hm]
  have his : i ∈ s := by by_contra h; simp [z,corner,h] at hzi
  have hei : z i = θ i := by simp [z,corner,his]
  have hrel : (θ,normPt z) ∈ Rset i := by
    refine ⟨hθ,normalSimplex hz hm,?_⟩
    intro j _
    change z j / mass z * θ i ≤ θ j * (z i / mass z)
    rw [hei,div_mul_eq_mul_div,mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hzθ j) (hθ.1 i)) hm.le
  have h := hap i _ hrel
  change θ i*u (normPt z) - (z i/mass z)*u θ ≤ δ at h
  rw [← hei] at h
  change 0 < mass z at hm
  have h' := mul_le_mul_of_nonneg_left h hm.le
  have he := div_mul_cancel₀ (z i) hm.ne'
  change mass z * u (normPt z) ≤ _
  apply le_of_mul_le_mul_left (a := z i) _ hzi
  linear_combination h' + mul_le_mul_of_nonneg_right hsum hd + (u θ)*he

theorem solution {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℝ, ∀ Ubar : Pt N → ℝ, InK Ubar → ∀ δ : ℝ, 0 ≤ δ →
      (∀ i, ∀ p ∈ Rset i, Bop i Ubar p ≤ δ) →
        ∃ U : Pt N → ℝ, InUcal U ∧ ∀ θ ∈ simplex N, |Ubar θ - U θ| ≤ C * δ := by
  classical
  letI : NeZero N := ⟨by omega⟩
  refine ⟨N,?_⟩
  intro u hu δ hd hap
  let v (θ : Pt N) := hull u (posv θ.ofLp)
  have hpos {θ : Pt N} (ht : θ ∈ simplex N) : posv θ.ofLp = θ.ofLp :=
    funext fun i => max_eq_left (ht.1 i)
  have eqv {θ : Pt N} (ht : θ ∈ simplex N) : v θ = hull u θ.ofLp := by simp [v,hpos ht]
  have below {θ : Pt N} (ht : θ ∈ simplex N) : u θ ≤ v θ := by
    rw [eqv ht,← w_on u θ ht]; exact under_hull hu.2.2 ht.1 le_rfl
  refine ⟨v,⟨⟨?_,fun θ ht => (hu.2.1 θ ht).trans (below ht),?_⟩,?_⟩,?_⟩
  · exact ((hull_cont hu.2.2).comp (PiLp.continuous_ofLp 2 _)).continuousOn
  · refine ⟨hu.2.2.1,?_⟩
    intro x hx y hy a b ha hb hab
    rw [eqv (hu.2.2.1 hx hy ha hb hab),eqv hx,eqv hy]
    change hull u (a • x.ofLp + b • y.ofLp) ≤ a*hull u x.ofLp+b*hull u y.ofLp
    exact (hull_add hu.2.2 (smul_nonneg ha hx.1) (smul_nonneg hb hy.1)).trans_eq (by
      rw [hull_scale u _ ha,hull_scale u _ hb])
  · intro i x hx y hy hxy
    rw [eqv hx,eqv hy]
    rcases hxy with ⟨hxi,hyi,hxy⟩
    have hle : (x i)⁻¹ • x.ofLp ≤ (y i)⁻¹ • y.ofLp := by
      intro j
      change (x i)⁻¹*x j ≤ (y i)⁻¹*y j
      rw [← div_eq_inv_mul,← div_eq_inv_mul]
      rcases eq_or_ne j i with rfl|hne
      · simp [hxi.ne',hyi.ne']
      exact hxy j hne
    have h := hull_mono hu.2.2 (smul_nonneg (inv_nonneg.mpr hxi.le) hx.1) hle
    rwa [hull_scale u _ (inv_nonneg.mpr hxi.le),hull_scale u _ (inv_nonneg.mpr hyi.le),
      ← div_eq_inv_mul,← div_eq_inv_mul] at h
  · intro θ ht
    rw [abs_of_nonpos (sub_nonpos.mpr (below ht)),eqv ht]
    have hh : hull u θ.ofLp ≤ u θ+(N:ℝ)*δ := ciSup_le (corner_bound hu hd hap ht)
    linarith
