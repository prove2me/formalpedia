-- Prove2me | solution 1 for UncoupledDyn.Continuum.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:26:20.858934+00:00
-- url     : https://prove2.me/submissions/40501df3-0d68-484e-8263-ee96deac4d2c

import Mathlib
import Definitions.hex_d6.hex_71.Def_UncoupledDyn_Continuum_Setting

open UncoupledDyn.Continuum

namespace L2Aux

lemma fin_ne (i : Fin 2) : i + 1 ≠ i := by revert i; decide
lemma fin_pp (i : Fin 2) : i + 1 + 1 = i := by revert i; decide
lemma fin_eq (k i : Fin 2) (h : k ≠ i) : k = i + 1 := by revert k i; decide

noncomputable def Gxi (ξ : Fin 2 → ℂ → ℂ) : Game := fun k x => -‖x k - ξ k (x (k + 1))‖ ^ 2

lemma mem_X {x : Fin 2 → ℂ} : x ∈ X ↔ ∀ k, x k ∈ D := by
  simp [X]

lemma update_mem_X {x : Fin 2 → ℂ} (hx : x ∈ X) (k : Fin 2) {z : ℂ} (hz : z ∈ D) :
    Function.update x k z ∈ X := by
  rw [mem_X] at *
  intro m
  by_cases h : m = k
  · subst h; simpa using hz
  · simpa [Function.update_of_ne h] using hx m

lemma Gxi_mem (ξ : Fin 2 → ℂ → ℂ) (h1 : ∀ i, ContinuousOn (ξ i) D ∧ Set.MapsTo (ξ i) D D)
    (h2 : ∀ i, ∃! z, z ∈ D ∧ ξ i (ξ (i + 1) z) = z) : Gxi ξ ∈ U0 :=
  ⟨ξ, h1, h2, fun _ _ _ => rfl⟩

lemma Gxi_nash (ξ : Fin 2 → ℂ → ℂ) {x : Fin 2 → ℂ} (hx : x ∈ X)
    (h : ∀ k, x k = ξ k (x (k + 1))) : IsNash (Gxi ξ) x := by
  refine ⟨hx, fun k z hz => ?_⟩
  have : Gxi ξ k x = 0 := by
    simp [Gxi, ← h k]
  rw [this]
  simp only [Gxi]
  have : (Function.update x k z) (k + 1) = x (k + 1) := Function.update_of_ne (fin_ne k) _ _
  simp [this]

lemma isNash_congr {G G' : Game} (h : ∀ k, ∀ s ∈ X, G k s = G' k s) {x : Fin 2 → ℂ}
    (hn : IsNash G x) : IsNash G' x := by
  refine ⟨hn.1, fun k z hz => ?_⟩
  have := hn.2 k z hz
  rwa [h k _ (update_mem_X hn.1 k hz), h k _ hn.1] at this

lemma uniq_X : ∀ x : Fin 2 → ℂ, x ∈ X → UniqueDiffWithinAt ℝ X x := by
  intro x hx
  have hconv : Convex ℝ X := convex_pi (fun _ _ => convex_closedBall 0 1)
  have hint : (interior X).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball, by simp⟩⟩
    intro y hy
    rw [mem_X]
    intro k
    have := norm_le_pi_norm y k
    simp only [D, Metric.mem_closedBall, dist_zero_right]
    have h2 : ‖y‖ < 1 := by simpa using hy
    linarith
  exact uniqueDiffWithinAt_convex hconv hint (subset_closure hx)

lemma spec_of_eigvec {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (z : ℂ)
    (w : n → ℂ) (hw : w ≠ 0) (h : M.mulVec w = z • w) : z ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff]
  intro hu
  have hdet : (algebraMap ℂ (Matrix n n ℂ) z - M).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  apply hw
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  rw [Matrix.sub_mulVec, h]
  simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma eigvec_of_spec (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (h : z ∈ spectrum ℂ M) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.mulVec v = z • v := by
  rw [spectrum.mem_iff] at h
  have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - M).det = 0 := by
    by_contra hne
    exact h ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨v, hv, hv2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv, ?_⟩
  have e : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z).mulVec v = z • v := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, e] at hv2
  exact (sub_eq_zero.mp hv2).symm

lemma deriv_zero (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (y : Fin 2 → ℂ) (hy : y ∈ X) (i j : Fin 2)
    (hd : DifferentiableWithinAt ℝ f X y) (hz : ∀ x ∈ X, x j = y j → f x j = 0)
    (hji : j ≠ i) (e : ℂ) (he : ‖e‖ ≤ 1) :
    (fderivWithin ℝ f X y (Pi.single i e)) j = 0 := by
  set L := fderivWithin ℝ f X y with hLdef
  have hL : HasFDerivWithinAt f L X y := hd.hasFDerivWithinAt
  have stepA : ∀ z ∈ D, L (Pi.single i (z - y i)) j = 0 := by
    intro z hz'
    set v : Fin 2 → ℂ := Pi.single i (z - y i) with hv
    set γ : ℝ → (Fin 2 → ℂ) := fun t => y + t • v with hγdef
    have hγ : ∀ t, HasDerivAt γ v t := by
      intro t
      have h := ((hasDerivAt_id t).smul_const v).const_add y
      rw [one_smul] at h; exact h
    have hyi : y i ∈ D := mem_X.mp hy i
    have hmem : ∀ t ∈ Set.Icc (0:ℝ) 1, γ t ∈ X := by
      intro t ht
      rw [mem_X]
      intro k
      by_cases hk : k = i
      · subst hk
        have := (convex_closedBall (0:ℂ) 1).add_smul_sub_mem hyi hz' ht
        simpa [hγdef, hv, D] using this
      · simpa [hγdef, hv, Pi.single_apply, hk] using mem_X.mp hy k
    have hγ0 : γ 0 = y := by simp [hγdef]
    have hcomp := (hL.congr_of_eventuallyEq (by exact Filter.Eventually.of_forall (fun _ => rfl)) rfl).comp_hasDerivWithinAt_of_eq (x := (0:ℝ))
      (hγ 0).hasDerivWithinAt (fun t ht => hmem t ht) (hγ0.symm ▸ rfl)
    have hcj := (hasDerivWithinAt_pi.mp hcomp) j
    have hzero : HasDerivWithinAt (fun t : ℝ => (f (γ t)) j) 0 (Set.Icc (0:ℝ) 1) 0 := by
      refine (hasDerivWithinAt_const (0:ℝ) _ (0:ℂ)).congr (fun t ht => ?_) ?_
      · apply hz _ (hmem t ht)
        simp [hγdef, hv, Pi.single_apply, hji]
      · apply hz _ (hmem 0 ⟨le_rfl, zero_le_one⟩)
        simp [hγdef]
    exact (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hcj hzero
  have h1 := stepA (e / 2) (by simpa [D, norm_div] using (by linarith : ‖e‖ / 2 ≤ 1))
  have h2 := stepA (-e / 2) (by simpa [D, norm_div] using (by linarith : ‖e‖ / 2 ≤ 1))
  have : (Pi.single i e : Fin 2 → ℂ) = Pi.single i (e / 2 - y i) - Pi.single i (-e / 2 - y i) := by
    rw [← Pi.single_sub]; congr 1; ring
  rw [this, map_sub]
  simp only [Pi.sub_apply, h1, h2, sub_zero]

def mk (i : Fin 2) (a : ℂ → ℂ) (c : ℂ) : Fin 2 → ℂ → ℂ := fun k => if k = i then a else fun _ => c

lemma mk_i (i : Fin 2) (a : ℂ → ℂ) (c w : ℂ) : mk i a c i w = a w := by simp [mk]
lemma mk_j (i : Fin 2) (a : ℂ → ℂ) (c w : ℂ) : mk i a c (i + 1) w = c := by
  simp [mk, fin_ne i]

lemma mk_mem (i : Fin 2) (a : ℂ → ℂ) (c : ℂ) (hc : c ∈ D)
    (ha : ContinuousOn a D ∧ Set.MapsTo a D D) : Gxi (mk i a c) ∈ U0 := by
  apply Gxi_mem
  · intro k
    by_cases hk : k = i
    · subst hk; simpa [mk] using ha
    · have : k = i + 1 := fin_eq k i hk
      subst this
      refine ⟨?_, ?_⟩
      · simp only [mk, if_neg (fin_ne i)]; exact continuousOn_const
      · simp only [mk, if_neg (fin_ne i)]; intro w _; exact hc
  · intro k
    by_cases hk : k = i
    · subst hk
      refine ⟨a c, ⟨ha.2 hc, ?_⟩, ?_⟩
      · rw [mk_j, mk_i]
      · rintro z ⟨_, hz⟩
        rw [mk_j, mk_i] at hz
        exact hz.symm
    · have : k = i + 1 := fin_eq k i hk
      subst this
      refine ⟨c, ⟨hc, ?_⟩, ?_⟩
      · rw [fin_pp, mk_j]
      · rintro z ⟨_, hz⟩
        rw [fin_pp, mk_j] at hz
        exact hz.symm

lemma mk_nash (i : Fin 2) (a : ℂ → ℂ) (c : ℂ) {x : Fin 2 → ℂ} (hx : x ∈ X)
    (h1 : x i = a (x (i + 1))) (h2 : x (i + 1) = c) : IsNash (Gxi (mk i a c)) x := by
  apply Gxi_nash _ hx
  intro k
  by_cases hk : k = i
  · subst hk; rw [mk_i]; exact h1
  · have : k = i + 1 := fin_eq k i hk
    subst this
    rw [fin_pp, mk_j]; exact h2

end L2Aux

open L2Aux in
theorem solution (F : (Fin 2 → ℂ) → Game → (Fin 2 → ℂ)) (hF : Uncoupled U0 F)
    (hNC : NashConvergent U0 F) (G : Game) (hG : G ∈ U0) (i : Fin 2) (y : Fin 2 → ℂ)
    (hy : y ∈ X) (hbest : ∀ z ∈ D, z ≠ y i → G i (Function.update y i z) < G i y) :
    F y G i = 0 ∧ FatkhullinPolyak.Discrete.IsHurwitz (ownJac F G i y) := by
  have hG0 := hG
  obtain ⟨ξ, hξ, hu, hGξ⟩ := hG
  have hyD : ∀ k, y k ∈ D := mem_X.mp hy
  have hfix : y i = ξ i (y (i + 1)) := by
    by_contra h
    have hz := (hξ i).2 (hyD (i + 1))
    have h1 := hbest (ξ i (y (i + 1))) hz (Ne.symm h)
    rw [hGξ i _ (update_mem_X hy i hz), hGξ i y hy] at h1
    simp [fin_ne i] at h1
    nlinarith [norm_nonneg (y i - ξ i (y (i + 1)))]
  set G' : Game := Gxi (mk i (ξ i) (y (i + 1))) with hG'def
  have hG'U : G' ∈ U0 := mk_mem i _ _ (hyD _) (hξ i)
  have hGG' : ∀ s ∈ X, G i s = G' i s := by
    intro s hs; rw [hGξ i s hs]; simp [hG'def, Gxi, mk_i]
  have hG'j : ∀ s ∈ X, G' (i + 1) s = -‖s (i + 1) - y (i + 1)‖ ^ 2 := by
    intro s hs; simp [hG'def, Gxi, fin_pp, mk_j]
  have hnash : IsNash G' y := mk_nash i _ _ hy hfix rfl
  obtain ⟨h0, hCD, hHur, -⟩ := hNC G' hG'U y hnash
  have hFi : ∀ x ∈ X, F x G i = F x G' i := fun x hx => hF G hG0 G' hG'U i hGG' x hx
  have hvan : ∀ x ∈ X, x (i + 1) = y (i + 1) → F x G' (i + 1) = 0 := by
    intro x hx hxj
    set G'' : Game := Gxi (mk i (fun _ => x i) (y (i + 1))) with hG''def
    have hG''U : G'' ∈ U0 :=
      mk_mem i _ _ (hyD _) ⟨continuousOn_const, fun _ _ => mem_X.mp hx i⟩
    have hn : IsNash G'' x := mk_nash i _ _ hx rfl hxj
    obtain ⟨h0', -⟩ := hNC G'' hG''U x hn
    have := hF G' hG'U G'' hG''U (i + 1)
      (fun s hs => by rw [hG'j s hs]; simp [hG''def, Gxi, fin_pp, mk_j]) x hx
    rw [this]; exact congrFun h0' (i + 1)
  have hdG' : DifferentiableWithinAt ℝ (fun x => F x G') X y := hCD.differentiableOn one_ne_zero y hy
  -- differentiability for G
  obtain ⟨z0, ⟨hz0D, hz0⟩, -⟩ := hu i
  set x0 : Fin 2 → ℂ := Function.update (fun _ => ξ (i + 1) z0) i z0 with hx0
  have hx0i : x0 i = z0 := by simp [hx0]
  have hx0j : x0 (i + 1) = ξ (i + 1) z0 := by simp [hx0, fin_ne i]
  have hx0X : x0 ∈ X := by
    rw [mem_X]; intro k
    by_cases hk : k = i
    · subst hk; rw [hx0i]; exact hz0D
    · rw [fin_eq k i hk, hx0j]; exact (hξ (i + 1)).2 hz0D
  have hnG0 : IsNash G x0 := by
    apply isNash_congr (G := Gxi ξ)
    · intro k s hs; rw [hGξ k s hs]; rfl
    · apply Gxi_nash ξ hx0X
      intro k
      by_cases hk : k = i
      · subst hk; rw [hx0i, hx0j]; exact hz0.symm
      · have := fin_eq k i hk; subst this
        rw [fin_pp, hx0i, hx0j]
  have hCDG := (hNC G hG0 x0 hnG0).2.1
  have hdG : DifferentiableWithinAt ℝ (fun x => F x G) X y := hCDG.differentiableOn one_ne_zero y hy
  have hcomp : ∀ v, (fderivWithin ℝ (fun x => F x G) X y v) i
      = (fderivWithin ℝ (fun x => F x G') X y v) i := by
    intro v
    have a := (hasFDerivWithinAt_pi'.mp hdG.hasFDerivWithinAt) i
    have b := (hasFDerivWithinAt_pi'.mp hdG'.hasFDerivWithinAt) i
    have b' : HasFDerivWithinAt (fun x => F x G i)
        ((ContinuousLinearMap.proj i).comp (fderivWithin ℝ (fun x => F x G') X y)) X y :=
      b.congr (fun x hx => hFi x hx) (hFi y hy)
    have := (uniq_X y hy).eq a b'
    exact congrArg (fun m => m v) this
  have hown : ownJac F G i y = fun k l => jac F G' y (i, k) (i, l) := by
    ext k l
    simp only [ownJac, ownJacOf, jac, jacOf]
    rw [hcomp]
  have hlow : ∀ k l, jac F G' y (i + 1, k) (i, l) = 0 := by
    intro k l
    simp only [jac, jacOf]
    have hb : ‖basisVec l‖ ≤ 1 := by fin_cases l <;> simp [basisVec]
    have := L2Aux.deriv_zero (fun x => F x G') y hy i (i + 1) hdG' (fun x hx hxj => hvan x hx hxj) (fin_ne i)
      (basisVec l) hb
    rw [this]; fin_cases k <;> simp [coord]
  refine ⟨?_, ?_⟩
  · rw [hFi y hy, h0]; rfl
  · intro z hz
    rw [hown] at hz
    obtain ⟨v, hv, hMv⟩ := eigvec_of_spec _ z hz
    set w : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = i then v p.2 else 0 with hw
    have hw0 : w ≠ 0 := by
      intro h; apply hv; ext l
      have := congrFun h (i, l); simpa [hw] using this
    have hsum : ∀ a k, (((jac F G' y).map (algebraMap ℝ ℂ)).mulVec w) (a, k)
        = ∑ l, ((jac F G' y (a, k) (i, l) : ℝ) : ℂ) * v l := by
      intro a k
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply]
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hw, hb]) (by simp)]
      simp [hw]
    have hMw : ((jac F G' y).map (algebraMap ℝ ℂ)).mulVec w = z • w := by
      ext ⟨a, k⟩
      rw [hsum]
      by_cases ha : a = i
      · subst ha
        have := congrFun hMv k
        simp [Matrix.mulVec, dotProduct, Matrix.map, Fin.sum_univ_two] at this
        simp [hw, Fin.sum_univ_two, this]
      · have : a = i + 1 := fin_eq a i ha
        subst this
        simp [hlow, hw, ha]
    have hspec : z ∈ spectrum ℂ (((Matrix.reindex finProdFinEquiv finProdFinEquiv) (jac F G' y)).map
        (algebraMap ℝ ℂ)) := by
      have h1 : z ∈ spectrum ℂ ((jac F G' y).map (algebraMap ℝ ℂ)) :=
        spec_of_eigvec _ z w hw0 hMw
      have h2 := (AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv)
        ((jac F G' y).map (algebraMap ℝ ℂ))).symm ▸ h1
      convert h2 using 2
      ext p q
      simp [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
    exact hHur z hspec
