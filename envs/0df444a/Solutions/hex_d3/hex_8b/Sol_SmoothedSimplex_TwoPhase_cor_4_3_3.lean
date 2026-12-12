-- Prove2me | solution 1 for SmoothedSimplex.TwoPhase.cor_4_3_3
-- status  : ACCEPTED   (disprove)
-- author  : @bhiaibogf
-- created : 2026-12-12T10:26:08.458+00:00
-- url     : https://prove2.me/submissions/bfe72ded-3548-4c0f-9b52-231765072484

import Definitions.hex_0b.hex_4f.Def_SmoothedSimplex_TwoPhase_kappaZero
import Definitions.hex_8d.hex_61.Def_SmoothedSimplex_TwoPhase_shadowBoundD

open MeasureTheory ProbabilityTheory SmoothedSimplex.TwoPhase

namespace ShadowCounterexample

private noncomputable def rowLaw (d : ℕ) (σ : ℝ) : Measure (Point d) :=
  (stdGaussian (Point d)).map (fun x => σ • x)

private instance rowLaw_probability (d : ℕ) (σ : ℝ) : IsProbabilityMeasure (rowLaw d σ) :=
  Measure.isProbabilityMeasure_map (Measurable.aemeasurable (by fun_prop))

private noncomputable def familyLaw (n d : ℕ) (σ : ℝ) : Measure (Fin n → Point d) :=
  Measure.pi fun _ => rowLaw d σ

private instance familyLaw_probability (n d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (familyLaw n d σ) := by
  unfold familyLaw
  infer_instance

private theorem rowLaw_neg {d : ℕ} (σ : ℝ) : (rowLaw d σ).map (fun x => -x) = rowLaw d σ := by
  have hneg : (stdGaussian (Point d)).map (fun x => -x) = stdGaussian (Point d) := by
    simpa using stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := Point d))
  let f : Point d → Point d := fun x => σ • x
  let neg : Point d → Point d := fun x => -x
  have he : neg ∘ f = f ∘ neg := by ext x; simp [neg, f]
  change ((stdGaussian (Point d)).map f).map neg = (stdGaussian (Point d)).map f
  rw [Measure.map_map (by fun_prop) (by fun_prop), he,
    ← Measure.map_map (by fun_prop) (by fun_prop), hneg]

private theorem rowLaw_ae_notMem_submodule {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {S : Submodule ℝ (Point d)} (hS : S < ⊤) : ∀ᵐ x ∂rowLaw d σ, x ∉ S := by
  obtain ⟨f, hf, hker⟩ := S.exists_le_ker_of_lt_top hS
  let ℓ : StrongDual ℝ (Point d) := LinearMap.toContinuousLinearMap f
  let m : StrongDual ℝ (Point d) := σ • ℓ
  have hℓ : ℓ ≠ 0 := by
    intro h
    apply hf
    ext x
    exact congrArg (fun L : StrongDual ℝ (Point d) => L x) h
  have hm : m ≠ 0 := smul_ne_zero hσ hℓ
  have hmap : (rowLaw d σ).map ℓ =
      gaussianReal (∫ x, m x ∂stdGaussian (Point d)) (‖m‖ ^ 2).toNNReal := by
    rw [rowLaw, Measure.map_map ℓ.continuous.measurable (by fun_prop)]
    have he : (ℓ : Point d → ℝ) ∘ (fun x => σ • x) = m := by
      ext x
      simp [m]
    rw [he, IsGaussian.map_eq_gaussianReal m, variance_dual_stdGaussian]
  have hvar : 0 < (‖m‖ ^ 2).toNNReal :=
    Real.toNNReal_pos.mpr (pow_pos (norm_pos_iff.mpr hm) _)
  have : NullSingletonClass ((rowLaw d σ).map ℓ) := by
    rw [hmap]
    exact nullSingletonClass_gaussianReal hvar.ne'
  have hae := ae_of_ae_map ℓ.continuous.measurable.aemeasurable
    ((Set.countable_singleton (0 : ℝ)).ae_notMem ((rowLaw d σ).map ℓ))
  filter_upwards [hae] with x hx
  exact fun hmem => hx (hker hmem)

/-- A tuple of at most `d` independent Gaussian draws is linearly independent almost surely. -/
private theorem ae_independent_tuple {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (k : ℕ) (hk : k ≤ d) :
    ∀ᵐ a ∂familyLaw k d σ, LinearIndependent ℝ a := by
  induction k with
  | zero => exact Filter.Eventually.of_forall fun _ => linearIndependent_empty_type
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Point d) 0
    have he : MeasurePreserving e.symm ((rowLaw d σ).prod (familyLaw k d σ))
        (familyLaw (k + 1) d σ) :=
      (measurePreserving_piFinSuccAbove (fun _ => rowLaw d σ) 0).symm e
    have hopen : IsOpen {a : Fin (k + 1) → Point d | LinearIndependent ℝ a} :=
      isOpen_setOfPred_linearIndependent
    rw [← he.map_eq, ae_map_iff he.aemeasurable hopen.measurableSet]
    have heq (p : Point d × (Fin k → Point d)) : e.symm p = Fin.cons p.1 p.2 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.consEquiv]
    have hmeas : MeasurableSet {p : Point d × (Fin k → Point d) |
        LinearIndependent ℝ (e.symm p)} := hopen.measurableSet.preimage he.measurable
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    apply (Measure.ae_ae_comm hmeas).mpr
    filter_upwards [ih (by omega)] with v hv
    have hspan : Submodule.span ℝ (Set.range v) < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro ht
      have h := finrank_le_of_span_eq_top ht
      rw [finrank_euclideanSpace_fin, Fintype.card_fin] at h
      omega
    filter_upwards [rowLaw_ae_notMem_submodule hσ hspan] with x hx
    rw [heq]
    exact hv.finCons hx

private theorem ae_independent_subset {n d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (I : Finset (Fin n)) (hI : I.card = d) :
    ∀ᵐ a ∂familyLaw n d σ, LinearIndependent ℝ (fun i : I => a i) := by
  classical
  let : DecidablePred (fun i => i ∈ I) := fun i => Finset.decidableMem i I
  let : Fintype I := Subtype.fintype (fun i => i ∈ I)
  let e : Fin d ≃ I := (finCongr hI.symm).trans I.equivFin.symm
  let r : (Fin n → Point d) → (I → Point d) := fun a i => a i
  have hr : MeasurePreserving r (familyLaw n d σ) (Measure.pi fun _ => rowLaw d σ) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin n => rowLaw d σ) (fun i => i ∈ I))
  have he := measurePreserving_piCongrLeft (fun _ : Fin d => rowLaw d σ) e.symm
  have hin : ∀ᵐ a ∂(Measure.pi fun _ : Fin d => rowLaw d σ), LinearIndependent ℝ a :=
    ae_independent_tuple hσ d (le_refl d)
  have hm := he.comp hr
  have hae := ae_of_ae_map hm.aemeasurable (hm.map_eq.symm ▸ hin)
  filter_upwards [hae] with a ha
  apply (linearIndependent_equiv e).mp
  convert ha using 1
  funext i
  simp [r, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast]

private def flip {n d : ℕ} (s : Fin n → Bool) (a : Fin n → Point d) : Fin n → Point d :=
  fun i => if s i then -a i else a i

private theorem flip_preserves {n d : ℕ} (σ : ℝ) (s : Fin n → Bool) :
    MeasurePreserving (flip (d := d) s) (familyLaw n d σ) (familyLaw n d σ) := by
  unfold flip familyLaw
  refine measurePreserving_pi _ _ (f := fun i (x : Point d) => if s i then -x else x) ?_
  intro i
  by_cases h : s i = true
  · simpa [h] using (show MeasurePreserving (fun x : Point d => -x)
      (rowLaw d σ) (rowLaw d σ) from ⟨by fun_prop, rowLaw_neg σ⟩)
  · simpa only [h, Bool.false_eq_true, if_false] using
      (show MeasurePreserving (fun x : Point d => x) (rowLaw d σ) (rowLaw d σ) from
        MeasurePreserving.id _)

/-- A linear functional equal to one on `S` and smaller on `T` exposes exactly `convexHull S`. -/
private theorem exposed_slice {d : ℕ} (S T : Set (Point d)) (φ : Point d →L[ℝ] ℝ)
    (hS : S.Nonempty) (hT : T.Nonempty) (hS1 : ∀ x ∈ S, φ x = 1)
    (hT1 : ∀ x ∈ T, φ x < 1) :
    IsExposed ℝ (convexHull ℝ (S ∪ T)) (convexHull ℝ S) := by
  have hlin : IsLinearMap ℝ (φ : Point d → ℝ) := φ.toLinearMap.isLinear
  have hSle := convexHull_min (fun x hx => (hS1 x hx).le) (convex_halfSpace_le hlin 1)
  have hSge := convexHull_min (fun x hx => (hS1 x hx).ge) (convex_halfSpace_ge hlin 1)
  have hTlt := convexHull_min hT1 (convex_halfSpace_lt hlin 1)
  have hUle := convexHull_min (t := {x | φ x ≤ 1}) (s := S ∪ T) (by
      rintro x (hx | hx)
      exacts [(hS1 x hx).le, (hT1 x hx).le]) (convex_halfSpace_le hlin 1)
  intro _
  refine ⟨φ, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact ⟨convexHull_mono Set.subset_union_left hx, fun y hy => (hUle hy).trans (hSge hx)⟩
  · rintro x ⟨hx, hmax⟩
    rw [convexHull_union hS hT, mem_convexJoin] at hx
    obtain ⟨s, hs⟩ := hS
    have hge : 1 ≤ φ x := by
      simpa only [hS1 s hs] using hmax s (subset_convexHull ℝ _ (Or.inl hs))
    obtain ⟨p, hp, q, hq, α, β, hα, hβ, hab, rfl⟩ := hx
    have hp1 : φ p = 1 := le_antisymm (hSle hp) (hSge hp)
    have hq1 : φ q < 1 := hTlt hq
    simp only [map_add, map_smul, smul_eq_mul, hp1] at hge
    have hβ0 : β = 0 := by nlinarith
    subst β
    have : α = 1 := by linarith
    subst α
    simpa using hp

/-- A proper exposed basis contributes to the encoded shadow by taking the objective to be zero. -/
private theorem mem_shadow_of_support {n d : ℕ} {a : Fin n → Point d} (z t : Point d)
    {I : Finset (Fin n)} (hI : I.card = d) (hne : I.Nonempty)
    (hind : LinearIndependent ℝ (fun i : I => a i)) (φ : Point d →L[ℝ] ℝ)
    (hI1 : ∀ i ∈ I, φ (a i) = 1) (hIc : ∀ i ∉ I, φ (a i) < 1) :
    I ∈ shadow a (fun _ => 1) z t := by
  classical
  let S := a '' (I : Set (Fin n))
  let T := {0} ∪ a '' (I : Set (Fin n))ᶜ
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨a i, i, hi, rfl⟩
  have hT : (0 : Point d) ∈ T := Or.inl rfl
  have hS1 : ∀ x ∈ S, φ x = 1 := by
    rintro _ ⟨i, hi, rfl⟩
    exact hI1 i hi
  have hT1 : ∀ x ∈ T, φ x < 1 := by
    rintro x (hx | ⟨i, hi, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hx, map_zero]; norm_num
    · exact hIc i hi
  have hU : S ∪ T = {0} ∪ Set.range a := by
    change a '' (I : Set (Fin n)) ∪ ({0} ∪ a '' (I : Set (Fin n))ᶜ) = _
    rw [Set.union_left_comm, ← Set.image_union, Set.union_compl_self, Set.image_univ]
  have hexp := exposed_slice S T φ hS ⟨0, hT⟩ hS1 hT1
  rw [hU] at hexp
  have hproper : convexHull ℝ S ≠ convexHull ℝ ({0} ∪ Set.range a) := by
    intro heq
    have hzero : (0 : Point d) ∈ convexHull ℝ S :=
      heq ▸ subset_convexHull ℝ _ (Or.inl rfl)
    have hlin : IsLinearMap ℝ (φ : Point d → ℝ) := φ.toLinearMap.isLinear
    have hge : 1 ≤ φ 0 := convexHull_min (fun x hx => (hS1 x hx).ge)
      (convex_halfSpace_ge hlin 1) hzero
    norm_num at hge
  have hcard := Finset.mem_powersetCard_univ.mpr hI
  unfold shadow
  refine Finset.mem_filter.mpr ⟨hcard, 0, Submodule.zero_mem _, ?_⟩
  unfold optSimp
  simp only [inv_one, one_smul, Finset.mem_filter]
  exact ⟨hcard, hind, hexp, hS.mono (subset_convexHull ℝ S), hproper,
    ⟨0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩⟩

/-- Each assignment of signs on the basis extends to signs exposing that basis. -/
private theorem exists_exposing_signs {n d : ℕ} (hd : 0 < d) {a : Fin n → Point d}
    (z t : Point d) {I : Finset (Fin n)} (hI : I.card = d)
    (hind : LinearIndependent ℝ (fun i : I => a i)) (u : I → Bool) :
    ∃ s : Fin n → Bool, (∀ i : I, s i = u i) ∧
      I ∈ shadow (flip s a) (fun _ => 1) z t := by
  classical
  let v : I → Point d := fun i => if u i then -a i else a i
  have hv : LinearIndependent ℝ v := by
    let w : I → ℝˣ := fun i => if u i then -1 else 1
    convert hind.units_smul w using 1
    ext i
    by_cases h : u i = true <;> simp [v, w, h]
  have hdim : Fintype.card I = Module.finrank ℝ (Point d) := by
    rwa [Fintype.card_coe, finrank_euclideanSpace_fin]
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hv hdim
  have hB (i : I) : B i = v i := by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank']
  let φ : Point d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B.constr ℝ (fun _ => 1))
  have hφ (i : I) : φ (v i) = 1 := by
    rw [← hB i]
    exact B.constr_basis ℝ (fun _ => 1) i
  let s : Fin n → Bool := fun i => if h : i ∈ I then u ⟨i, h⟩ else decide (0 < φ (a i))
  have hs (i : I) : s i = u i := dif_pos i.property
  refine ⟨s, hs, mem_shadow_of_support z t hI (Finset.card_pos.mp (hI ▸ hd)) ?_ φ ?_ ?_⟩
  · simpa only [flip, hs] using hv
  · intro i hi
    simpa only [flip, hs (⟨i, hi⟩ : I)] using hφ ⟨i, hi⟩
  · intro i hi
    by_cases h : 0 < φ (a i)
    · simp [flip, s, hi, h]
      linarith
    · simp [flip, s, hi, h]
      linarith

private theorem exposing_sign_count {n d : ℕ} (hd : 0 < d) {a : Fin n → Point d}
    (z t : Point d) {I : Finset (Fin n)} (hI : I.card = d)
    (hind : LinearIndependent ℝ (fun i : I => a i)) :
    (2 : ℝ) ^ d ≤ ∑ s : Fin n → Bool,
      if I ∈ shadow (flip s a) (fun _ => 1) z t then 1 else 0 := by
  classical
  choose f hf hmem using exists_exposing_signs hd z t hI hind
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := Finset.univ.filter (fun s => I ∈ shadow (flip s a) (fun _ => 1) z t)) f
    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem u⟩) (by
      intro u _ v _ huv
      ext i
      rw [← hf u i, huv, hf v i])
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hI] at hcard
  rw [Finset.sum_boole]
  exact_mod_cast hcard

private theorem shadow_card_as_sum {n d : ℕ} (a : Fin n → Point d) (z t : Point d) :
    ((shadow a (fun _ => 1) z t).card : ℝ) =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        if I ∈ shadow a (fun _ => 1) z t then 1 else 0 := by
  classical
  rw [Finset.sum_boole]
  apply congrArg (fun s : Finset (Finset (Fin n)) => (s.card : ℝ))
  ext I
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.filter_subset _ _ h, h⟩, And.right⟩

/-- Average over all rowwise sign flips and count the exposed bases in the resulting sum. -/
private theorem shadow_integral_lower {n d : ℕ} {σ : ℝ} (hd : 0 < d) (hσ : σ ≠ 0)
    (z t : Point d) (hint : Integrable (fun a => ((shadow a (fun _ => 1) z t).card : ℝ))
      (familyLaw n d σ)) :
    (n.choose d : ℝ) * (2 : ℝ)^d ≤
      (2 : ℝ)^n * ∫ a, ((shadow a (fun _ => 1) z t).card : ℝ) ∂familyLaw n d σ := by
  classical
  let bases := (Finset.univ : Finset (Fin n)).powersetCard d
  let G : (Fin n → Point d) → ℝ := fun a => (shadow a (fun _ => 1) z t).card
  have hgood : ∀ᵐ a ∂familyLaw n d σ, ∀ I : bases, LinearIndependent ℝ (fun i : I.1 => a i) :=
    ae_all_iff.mpr (fun I => ae_independent_subset hσ I.1 (Finset.mem_powersetCard_univ.mp I.2))
  have hpoint : ∀ᵐ a ∂familyLaw n d σ,
      (n.choose d : ℝ) * (2 : ℝ)^d ≤ ∑ s : Fin n → Bool, G (flip s a) := by
    filter_upwards [hgood] with a ha
    calc
      (n.choose d : ℝ) * (2 : ℝ)^d = ∑ _I ∈ bases, (2 : ℝ)^d := by
        simp [bases, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ ∑ I ∈ bases, ∑ s : Fin n → Bool,
          if I ∈ shadow (flip s a) (fun _ => 1) z t then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun I hI =>
          exposing_sign_count hd z t (Finset.mem_powersetCard_univ.mp hI) (ha ⟨I, hI⟩)
      _ = ∑ s : Fin n → Bool, G (flip s a) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => (shadow_card_as_sum (flip s a) z t).symm
  have hflip (s : Fin n → Bool) : Integrable (fun a => G (flip s a)) (familyLaw n d σ) :=
    (flip_preserves σ s).integrable_comp_of_integrable hint
  have hsum : Integrable (fun a => ∑ s : Fin n → Bool, G (flip s a)) (familyLaw n d σ) :=
    integrable_finsetSum _ (fun s _ => hflip s)
  have he := integral_mono_ae (integrable_const _) hsum hpoint
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun s _ => hflip s)] at he
  have hchange (s : Fin n → Bool) :
      (∫ a, G (flip s a) ∂familyLaw n d σ) = ∫ a, G a ∂familyLaw n d σ := by
    have hs := flip_preserves (d := d) σ s
    exact (integral_map hs.aemeasurable (hs.map_eq.symm ▸ hint.aestronglyMeasurable)).symm.trans
      (by rw [hs.map_eq])
  simp only [hchange, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  exact he

private theorem chosen_noise_admissible :
    (1 / 1536 : ℝ) ≤ 1 / (3 * Real.sqrt ((256 : ℝ) * Real.log (512 : ℝ))) := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (512 : ℝ) by norm_num)
  have hsqrt : Real.sqrt ((256 : ℝ) * Real.log (512 : ℝ)) ≤ 512 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have hpos : 0 < Real.sqrt ((256 : ℝ) * Real.log (512 : ℝ)) :=
    Real.sqrt_pos_of_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  apply (le_div_iff₀ (mul_pos (by norm_num) hpos)).mpr
  linarith

private theorem bounds_incompatible :
    (2 : ℝ)^512 * (shadowBoundD 512 256 (1 / 1536) + 1) <
      ((512 : ℕ).choose 256 : ℝ) * (2 : ℝ)^256 := by
  have hchooseReal (d : ℕ) (hd : 4 ≤ d) :
      (4 : ℝ)^d < (d : ℝ) * ((2 * d).choose d : ℝ) := by
    exact_mod_cast Nat.four_pow_lt_mul_centralBinom d hd
  have hchoose : (4 : ℝ)^256 < 256 * ((512 : ℕ).choose 256 : ℝ) :=
    hchooseReal 256 (by decide)
  apply lt_of_mul_lt_mul_right (a := (256 : ℝ)) _ (by norm_num)
  calc
    (2 : ℝ)^512 * (shadowBoundD 512 256 (1 / 1536) + 1) * 256
        < (4 : ℝ)^256 * (2 : ℝ)^256 := by
      unfold shadowBoundD
      rw [min_eq_left (by simpa only [Nat.cast_ofNat] using chosen_noise_admissible)]
      rw [show (2 : ℝ)^512 = ((2 : ℝ)^256)^2 from pow_mul (2 : ℝ) 256 2]
      norm_num
    _ < ((512 : ℕ).choose 256 : ℝ) * (2 : ℝ)^256 * 256 := by
      rw [mul_comm (_ * (2 : ℝ)^256), ← mul_assoc]
      exact mul_lt_mul_of_pos_right hchoose (by positivity)

end ShadowCounterexample

open ShadowCounterexample

/-- The formal shadow counts exposed bases with the zero objective, which yields a counterexample
already for centered isotropic Gaussian input and constant right-hand sides. -/
theorem solution : ¬ (∀ {n d : ℕ} (_hd : 3 ≤ d) (_hnd : d < n)
    (c : Fin n → Point d) (L : Fin n → Point d →ₗ[ℝ] Point d)
    (y : Fin n → ℝ) (_hy : ∀ i, 0 < y i) (z t : Point d)
    (_hz : ‖z‖ = 1) (_ht : ‖t‖ = 1)
    (_hind : LinearIndependent ℝ (fun i : Fin 2 => if i = 0 then z else t))
    (σ : ℝ) (_hσ : 0 < σ)
    (_hlo : ∀ i v, σ * ‖v‖ ≤ ‖L i v‖)
    (_hhi : ∀ i v, ‖L i v‖ ≤
      (1 / (3 * Real.sqrt ((d : ℝ) * Real.log n))) * ‖v‖),
    MeasureTheory.Integrable
      (fun a => ((shadow a y z t).card : ℝ)) (affineGaussianFamily c L) ∧
    (∫ a, ((shadow a y z t).card : ℝ) ∂(affineGaussianFamily c L)) ≤
      shadowBoundD n d (σ / ((1 + sSup (Set.range (fun i : Fin n => ‖c i‖))) *
        (sSup (Set.range y) / sInf (Set.range y)))) + 1) := by
  intro h
  let σ : ℝ := 1 / 1536
  let L : Fin 512 → Point 256 →ₗ[ℝ] Point 256 := fun _ => σ • LinearMap.id
  let B := EuclideanSpace.basisFun (Fin 256) ℝ
  let z : Point 256 := B 0
  let t : Point 256 := B 1
  let e : Fin 2 ↪ Fin 256 := Fin.castLEEmb (by decide)
  have he : (fun i : Fin 2 => if i = 0 then z else t) = fun i => B (e i) := by
    funext i
    fin_cases i <;> rfl
  have hind : LinearIndependent ℝ (fun i : Fin 2 => if i = 0 then z else t) := by
    rw [he]
    exact B.toBasis.linearIndependent.comp e e.injective
  have hσ : 0 < σ := by norm_num [σ]
  have hn (i : Fin 512) (v : Point 256) : ‖L i v‖ = σ * ‖v‖ := by
    simp [L, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
  have hhi (i : Fin 512) (v : Point 256) :
      ‖L i v‖ ≤ (1 / (3 * Real.sqrt ((256 : ℝ) * Real.log 512))) * ‖v‖ := by
    rw [hn i v]
    exact mul_le_mul_of_nonneg_right chosen_noise_admissible (norm_nonneg v)
  obtain ⟨hint, hupper⟩ := h (n := 512) (d := 256) (by decide) (by decide)
    (fun _ => 0) L (fun _ => 1) (fun _ => one_pos) z t (B.norm_eq_one 0) (B.norm_eq_one 1)
    hind σ hσ (fun i v => (hn i v).ge) hhi
  have hμ : affineGaussianFamily (fun _ => 0) L = familyLaw 512 256 σ := by
    simp [affineGaussianFamily, familyLaw, rowLaw, L]
  rw [hμ] at hint hupper
  have hupper' : (∫ a, ((shadow a (fun _ => 1) z t).card : ℝ) ∂familyLaw 512 256 σ) ≤
      shadowBoundD 512 256 σ + 1 := by
    simpa only [norm_zero, Set.range_const, csSup_singleton, csInf_singleton,
      div_self, one_ne_zero, add_zero, one_mul, div_one] using hupper
  have hlower := shadow_integral_lower (by decide : 0 < 256) hσ.ne' z t hint
  have hmul := mul_le_mul_of_nonneg_left hupper' (by positivity : 0 ≤ (2 : ℝ)^512)
  exact (not_lt_of_ge (hlower.trans hmul)) bounds_incompatible
