-- Prove2me | solution 1 for FuzzyGames.TUCore.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T12:47:16.349738+00:00
-- url     : https://prove2.me/submissions/f31bd880-d56c-4b5c-90c7-587e3a1dfea2

import Mathlib
import Definitions.hex_91.hex_84.Def_FuzzyGames_TUCore_Basic
set_option autoImplicit false
namespace FuzzyGames.TUCore

lemma coal_univ_eq (n : ℕ) :
    FuzzyGames.NTUCore.coal (Finset.univ : Finset (Fin n)) = fun _ => (1 : ℝ) := by
  funext i; simp [FuzzyGames.NTUCore.coal]

/-- A supergradient. -/
lemma core_point {n : ℕ} (P : (Fin n → ℝ) → ℝ)
    (hconc0 : ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) P)
    (hom : ∀ t : ℝ, 0 < t → ∀ τ : Fin n → ℝ, 0 ≤ τ → P (t • τ) = t * P τ)
    (hadd : ∀ τ σ : Fin n → ℝ, 0 ≤ τ → 0 ≤ σ → P τ + P σ ≤ P (τ + σ)) :
    ∃ c : Fin n → ℝ, ∑ i, c i = P (fun _ => 1) ∧
      ∀ τ : Fin n → ℝ, 0 ≤ τ → P τ ≤ ∑ i, τ i * c i := by
  set O : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)) with hOdef
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
  have hOmem : ∀ σ, σ ∈ O ↔ ∀ i, 0 < σ i := by
    intro σ; simp [hOdef, Set.mem_pi]
  have hOconv : Convex ℝ O := by
    intro x hx y hy a b ha hb hab
    rw [hOmem] at *
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · subst h
      have : b = 1 := by linarith
      subst this
      simpa using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)
  have hnn : ∀ σ ∈ O, 0 ≤ σ := fun σ hσ i => ((hOmem σ).1 hσ i).le
  have hconc : ConcaveOn ℝ O P := hconc0.subset (fun σ hσ => hnn σ hσ) hOconv
  have hcont : ContinuousOn P O := hconc.continuousOn hO
  set S : Set ((Fin n → ℝ) × ℝ) := {p | p.1 ∈ O ∧ p.2 < P p.1} with hS
  have hSopen : IsOpen S := by
    have : S = {p : (Fin n → ℝ) × ℝ | p.1 ∈ O} ∩ (fun p : (Fin n → ℝ) × ℝ => P p.1 - p.2) ⁻¹' Set.Ioi 0 := by
      ext p; simp [hS, sub_pos]
    rw [this]
    refine ContinuousOn.isOpen_inter_preimage ?_ (hO.preimage continuous_fst) isOpen_Ioi
    exact (hcont.comp continuous_fst.continuousOn (fun p hp => hp)).sub continuous_snd.continuousOn
  have hSconv : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_⟩
    · exact hOconv hp.1 hq.1 ha hb hab
    · have hc := hconc.2 hp.1 hq.1 ha hb hab
      simp only [smul_eq_mul] at hc
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rcases ha.eq_or_lt with h | h
      · subst h
        have : b = 1 := by linarith
        subst this
        have := hq.2
        nlinarith
      · have h1 : a * p.2 < a * P p.1 := mul_lt_mul_of_pos_left hp.2 h
        have h2 : b * q.2 ≤ b * P q.1 := mul_le_mul_of_nonneg_left hq.2.le hb
        linarith
  have h1O : (fun _ : Fin n => (1 : ℝ)) ∈ O := (hOmem _).2 (fun _ => one_pos)
  have hp0 : ((fun _ : Fin n => (1 : ℝ)), P (fun _ => 1)) ∉ S := fun h => lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSconv hSopen hp0
  set a : Fin n → ℝ := fun i => f (Pi.single i 1, 0) with ha
  set b : ℝ := f (0, 1) with hb
  have hdec : ∀ (σ : Fin n → ℝ) (t : ℝ), f (σ, t) = ∑ i, σ i * a i + t * b := by
    intro σ t
    have e : (σ, t) = ∑ i, σ i • ((Pi.single i (1 : ℝ) : Fin n → ℝ), (0 : ℝ)) + t • ((0 : Fin n → ℝ), (1 : ℝ)) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    rfl
  have hf' : ∀ σ ∈ O, ∀ t, t < P σ →
      ∑ i, σ i * a i + t * b < ∑ i, (1 : ℝ) * a i + P (fun _ => 1) * b := by
    intro σ hσ t ht
    have := hf (σ, t) ⟨hσ, ht⟩
    rw [hdec, hdec] at this
    exact this
  set A : (Fin n → ℝ) → ℝ := fun σ => ∑ i, σ i * a i with hA
  have hA1 : ∀ (s : ℝ) σ, A (s • σ) = s * A σ := by
    intro s σ
    simp [hA, Finset.mul_sum, mul_assoc]
  have hbpos : 0 < b := by
    have := hf' _ h1O (P (fun _ => 1) - 1) (by linarith)
    nlinarith
  set K : ℝ := A (fun _ => 1) + b * P (fun _ => 1) with hK
  have h2 : ∀ σ ∈ O, A σ + P σ * b ≤ K := by
    intro σ hσ
    by_contra hcon
    push Not at hcon
    set g := A σ + P σ * b - K with hg
    have hgpos : 0 < g := by linarith
    have hgb : 0 < g / (2 * b) := by positivity
    have hbt := hf' σ hσ (P σ - g / (2 * b)) (by linarith)
    have e : g / (2 * b) * b = g / 2 := by field_simp
    have : (P σ - g / (2 * b)) * b = P σ * b - g / 2 := by rw [sub_mul, e]
    have hA' : ∑ i, σ i * a i = A σ := rfl
    have hA1' : ∑ i, (1 : ℝ) * a i = A (fun _ => 1) := rfl
    rw [hA', hA1', this] at hbt
    linarith
  have h3 : ∀ σ ∈ O, ∀ s : ℝ, 0 < s → s * (A σ + P σ * b) ≤ K := by
    intro σ hσ s hs
    have hsO : s • σ ∈ O := by
      rw [hOmem] at *
      intro i; simpa using mul_pos hs (hσ i)
    have h := h2 _ hsO
    have h4 : s * P σ ≤ P (s • σ) := (hom s hs σ (hnn σ hσ)).ge
    rw [hA1] at h
    have h5 := mul_le_mul_of_nonneg_right h4 hbpos.le
    nlinarith
  have hX : ∀ σ ∈ O, A σ + P σ * b ≤ 0 := by
    intro σ hσ
    by_contra hcon
    push Not at hcon
    have := h3 σ hσ ((|K| + 1) / (A σ + P σ * b)) (by positivity)
    rw [div_mul_cancel₀ _ hcon.ne'] at this
    linarith [le_abs_self K]
  have hK0 : K = 0 := by
    have hk1 : K ≤ 0 := by
      have := hX _ h1O
      simpa [hK, mul_comm] using this
    have := h3 _ h1O (1 / 2) (by norm_num)
    have e : A (fun _ => 1) + P (fun _ => 1) * b = K := by rw [hK]; ring
    rw [e] at this
    linarith
  refine ⟨fun i => -(a i / b), ?_, ?_⟩
  · have e : ∑ i, -(a i / b) = -(A (fun _ => 1)) / b := by
      simp only [hA, one_mul]
      rw [neg_div, Finset.sum_div, Finset.sum_neg_distrib]
    rw [e, div_eq_iff hbpos.ne']
    linarith
  · intro τ hτ
    have e : ∑ i, τ i * -(a i / b) = -(A τ) / b := by
      simp only [hA]
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [e, le_div_iff₀ hbpos]
    have h1pos : (fun i => τ i + 1) ∈ O := (hOmem _).2 (fun i => by have h := hτ i; simp only [Pi.zero_apply] at h; linarith)
    have hsum : (fun i => τ i + 1) = τ + (fun _ => 1) := by funext i; simp
    have hadd := hadd τ (fun _ => 1) hτ (fun _ => zero_le_one)
    have hx := hX _ h1pos
    rw [hsum] at hx
    have hAadd : A (τ + fun _ => 1) = A τ + A (fun _ => 1) := by
      simp [hA, add_mul, Finset.sum_add_distrib]
    rw [hAadd] at hx
    have hx1 : A (fun _ => 1) + P (fun _ => 1) * b = 0 := by rw [← hK0, hK]; ring
    nlinarith [mul_le_mul_of_nonneg_right hadd hbpos.le]

lemma main {n : ℕ} (v : (Fin n → ℝ) → ℝ) (hv : IsFuzzyTUGame v)
    (hconc : ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) v) :
    (Convex ℝ (fuzzyCore v) ∧ IsCompact (fuzzyCore v) ∧ (fuzzyCore v).Nonempty) ∧
      (DifferentiableAt ℝ v (FuzzyGames.NTUCore.coal Finset.univ) →
        fuzzyCore v = {grad v (FuzzyGames.NTUCore.coal Finset.univ)}) := by
  have hom := hv.2
  have hadd : ∀ τ σ : Fin n → ℝ, 0 ≤ τ → 0 ≤ σ → v τ + v σ ≤ v (τ + σ) := by
    intro τ σ hτ hσ
    have h := hconc.2 (show τ ∈ Set.Ici (0 : Fin n → ℝ) from hτ) (show σ ∈ Set.Ici (0 : Fin n → ℝ) from hσ)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have e : τ + σ = (2:ℝ) • ((1/2 : ℝ) • τ + (1/2 : ℝ) • σ) := by
      funext i; simp; ring
    have h2 := hom 2 (by norm_num) ((1/2 : ℝ) • τ + (1/2 : ℝ) • σ)
      (add_nonneg (smul_nonneg (by norm_num) hτ) (smul_nonneg (by norm_num) hσ))
    rw [e, h2]
    simp only [smul_eq_mul] at h
    linarith
  have hcore : ∀ c, c ∈ fuzzyCore v ↔ (∑ i, c i = v (fun _ => 1) ∧
      ∀ τ ∈ FuzzyGames.NTUCore.cube n, ∑ i, τ i * c i ≥ v τ) := by
    intro c; simp only [fuzzyCore, coal_univ_eq, Set.mem_setOf_eq]
  have hne : (fuzzyCore v).Nonempty := by
    obtain ⟨c, h1, h2⟩ := core_point v hconc hom hadd
    exact ⟨c, (hcore c).2 ⟨h1, fun τ hτ => h2 τ hτ.1⟩⟩
  refine ⟨⟨?_, ?_, hne⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    rw [hcore] at *
    refine ⟨?_, fun τ hτ => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx.1, hy.1]
      rw [← add_mul, hab, one_mul]
    · have h1 := hx.2 τ hτ
      have h2 := hy.2 τ hτ
      have : ∑ i, τ i * (a • x + b • y) i = a * ∑ i, τ i * x i + b * ∑ i, τ i * y i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
        (by rw [← add_mul, hab, one_mul] : v τ = a * v τ + b * v τ)]
  · have hclosed : IsClosed (fuzzyCore v) := by
      have : fuzzyCore v = {c | ∑ i, c i = v (fun _ => 1)} ∩
          ⋂ τ ∈ FuzzyGames.NTUCore.cube n, {c | v τ ≤ ∑ i, τ i * c i} := by
        ext c; rw [hcore]; simp [Set.mem_iInter, ge_iff_le]
      rw [this]
      refine IsClosed.inter (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i))
        continuous_const) (isClosed_biInter (fun τ _ => ?_))
      exact isClosed_le continuous_const
        (continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i)))
    set L : Fin n → ℝ := fun i => v (Pi.single i 1) with hL
    set U : Fin n → ℝ := fun i => v (fun _ => 1) - ∑ j ∈ Finset.univ.erase i, L j with hU
    have hsub : fuzzyCore v ⊆ Set.Icc L U := by
      intro c hc
      rw [hcore] at hc
      have hlow : ∀ i, L i ≤ c i := by
        intro i
        have hcube : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ FuzzyGames.NTUCore.cube n := by
          constructor
          · intro j; by_cases h : j = i <;> simp [Pi.single_apply, h]
          · intro j; by_cases h : j = i <;> simp [Pi.single_apply, h]
        have := hc.2 _ hcube
        simpa [Pi.single_apply] using this
      refine ⟨hlow, fun i => ?_⟩
      have hs := hc.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
      have : ∑ j ∈ Finset.univ.erase i, L j ≤ ∑ j ∈ Finset.univ.erase i, c j :=
        Finset.sum_le_sum (fun j _ => hlow j)
      simp only [hU]
      linarith
    exact (isCompact_Icc).of_isClosed_subset hclosed hsub
  · intro hd
    rw [coal_univ_eq] at hd ⊢
    have hext : ∀ c ∈ fuzzyCore v, ∀ τ : Fin n → ℝ, 0 ≤ τ → v τ ≤ ∑ i, τ i * c i := by
      intro c hc τ hτ
      rw [hcore] at hc
      have hM : 0 < 1 + ∑ i, τ i :=
        add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _ => hτ i))
      set M := 1 + ∑ i, τ i with hMdef
      have hτ' : M⁻¹ • τ ∈ FuzzyGames.NTUCore.cube n := by
        refine ⟨smul_nonneg (inv_nonneg.2 hM.le) hτ, fun i => ?_⟩
        have : τ i ≤ M := by
          have := Finset.single_le_sum (f := τ) (fun j _ => hτ j) (Finset.mem_univ i)
          linarith
        simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        rw [inv_mul_le_iff₀ hM]; linarith
      have h1 := hc.2 _ hτ'
      have e : τ = M • (M⁻¹ • τ) := by
        rw [smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
      have h2 := hom M hM (M⁻¹ • τ) hτ'.1
      have h3 : ∑ i, τ i * c i = M * ∑ i, (M⁻¹ • τ) i * c i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [h3]
      calc v τ = v (M • (M⁻¹ • τ)) := by rw [← e]
        _ = M * v (M⁻¹ • τ) := h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hM.le
    have hsub : fuzzyCore v ⊆ {grad v (fun _ => 1)} := by
      intro c hc
      have hc' := (hcore c).1 hc
      rw [Set.mem_singleton_iff]
      funext i
      set e : Fin n → ℝ := Pi.single i 1 with he
      set γ : ℝ → (Fin n → ℝ) := fun t => (fun _ => (1:ℝ)) + t • e with hγ
      have hγd : HasDerivAt γ e 0 := by
        have := ((hasDerivAt_id (0:ℝ)).smul_const e).const_add (fun _ : Fin n => (1:ℝ))
        simpa [hγ] using this
      have hγ0 : γ 0 = fun _ => 1 := by simp [hγ]
      have hvd : HasFDerivAt v (fderiv ℝ v (fun _ => 1)) (γ 0) := by
        rw [hγ0]; exact hd.hasFDerivAt
      have hcomp := hvd.comp_hasDerivAt (0:ℝ) hγd
      set g : ℝ → ℝ := fun t => v (γ t) - v (fun _ => 1) - t * c i with hg
      have hgd : HasDerivAt g (fderiv ℝ v (fun _ => 1) e - c i) 0 := by
        have h2 : HasDerivAt (fun t => v (γ t) - v (fun _ => 1) - t * c i)
            (fderiv ℝ v (fun _ => 1) e - 1 * c i) 0 :=
          (hcomp.sub_const (v (fun _ => 1))).sub ((hasDerivAt_id' (0:ℝ)).mul_const (c i))
        rw [one_mul] at h2
        exact h2
      have hmax : IsLocalMax g 0 := by
        have hnhds : Set.Ioo (-1:ℝ) 1 ∈ nhds (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
        filter_upwards [hnhds] with t ht
        have hnn : 0 ≤ γ t := by
          intro j
          have h1 := ht.1; have h2 := ht.2
          simp only [hγ, he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply]
          by_cases hj : j = i
          · simp [hj]; linarith
          · simp [hj]
        have h := hext c hc _ hnn
        have hs : ∑ j, γ t j * c j = v (fun _ => 1) + t * c i := by
          rw [← hc'.1]
          simp only [hγ, he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
          have h2 : ∑ j, t * (Pi.single i (1:ℝ) : Fin n → ℝ) j * c j = t * c i := by
            rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
            simp
          rw [h2]
          simp
        have hg0 : g 0 = 0 := by simp [hg, hγ0]
        rw [hg0]
        simp only [hg]
        linarith
      have h0 := hmax.hasDerivAt_eq_zero hgd
      have : grad v (fun _ => 1) i = fderiv ℝ v (fun _ => 1) e := rfl
      rw [this]
      simp only [Pi.single_apply] at *
      linarith
    exact Set.Subset.antisymm hsub (by
      intro x hx
      obtain ⟨c, hc⟩ := hne
      rw [Set.mem_singleton_iff] at hx
      have := Set.mem_singleton_iff.1 (hsub hc)
      rw [hx, ← this]; exact hc)

end FuzzyGames.TUCore

theorem solution {n : ℕ} (v : (Fin n → ℝ) → ℝ) (hv : FuzzyGames.TUCore.IsFuzzyTUGame v)
    (hconc : ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) v) :
    (Convex ℝ (FuzzyGames.TUCore.fuzzyCore v) ∧ IsCompact (FuzzyGames.TUCore.fuzzyCore v) ∧
      (FuzzyGames.TUCore.fuzzyCore v).Nonempty) ∧
      (DifferentiableAt ℝ v (FuzzyGames.NTUCore.coal Finset.univ) →
        FuzzyGames.TUCore.fuzzyCore v =
          {FuzzyGames.TUCore.grad v (FuzzyGames.NTUCore.coal Finset.univ)}) :=
  FuzzyGames.TUCore.main v hv hconc
