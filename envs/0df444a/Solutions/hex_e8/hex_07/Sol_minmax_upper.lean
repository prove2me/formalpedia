-- Prove2me | solution 1 for minmax_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:22.230591+00:00
-- url     : https://prove2.me/submissions/a288f4db-32b6-4432-8624-2d8dd9581cb8

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_d8.hex_db.Thm_energy_sum
public import Theorems.hex_e8.hex_fd.Thm_mass_sum
public import Theorems.hex_4c.hex_2b.Thm_massW_test
public import Theorems.hex_1b.hex_d5.Thm_quad_bound
public import Theorems.hex_82.hex_db.Thm_exists_test_gram
public import Theorems.hex_02.hex_7b.Thm_dirichletEnergy_test


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {m : ℕ} {e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℕ → ℝ}
    (horth : ∀ i < m, ∀ l < m, ⟪e i, e l⟫_ℝ = if i = l then 1 else 0)
    (heig : ∀ i < m, greenOp hw.meas hw.bound (e i) = μ i • e i ∧ 0 < μ i)
    (hmax : ∀ i < m, ∀ x, (∀ l < i, ⟪e l, x⟫_ℝ = 0) →
      ⟪greenOp hw.meas hw.bound x, x⟫_ℝ ≤ μ i * ‖x‖ ^ 2)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    minmax (testFunctions (ball 0 1)) (wRayleigh (fun η => a η ^ 2)) j ≤
      ENNReal.ofReal (1 / μ (j - 1)) := by
  classical
  set ν := μ (j - 1)
  have hν : 0 < ν := (heig (j - 1) (by omega)).2
  -- the eigenvalues are decreasing
  have hμν : ∀ i : Fin j, ν ≤ μ i := by
    intro i
    have hi : (i : ℕ) < m := by omega
    have h := hmax i hi (e (j - 1)) fun l hl => by
      rw [horth l (by omega) (j - 1) (by omega)]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      omega
    rw [(heig (j - 1) (by omega)).1, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    have hn : ‖e (j - 1)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, horth _ (by omega) _ (by omega)]; simp
    rw [hn] at h; simpa using h
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  set η := min (ν ^ 2 / (2 * (j + 1))) (ε * ν ^ 2 / ((j + 1) * (1 + 1 / ν + ε)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η * j ≤ ν ^ 2 / 2 := by
    have : η ≤ ν ^ 2 / (2 * (j + 1)) := min_le_left _ _
    calc η * j ≤ ν ^ 2 / (2 * (j + 1)) * j := by gcongr
      _ ≤ ν ^ 2 / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ν]
  have hη2 : η * j * (1 + 1 / ν + ε) ≤ ε * ν ^ 2 := by
    have : η ≤ ε * ν ^ 2 / ((j + 1) * (1 + 1 / ν + ε)) := min_le_right _ _
    have hpos : 0 < (1 + 1 / ν + (ε : ℝ)) := by positivity
    calc η * j * (1 + 1 / ν + ε) ≤ ε * ν ^ 2 / ((j + 1) * (1 + 1 / ν + ε)) * j *
          (1 + 1 / ν + ε) := by gcongr
      _ = ε * ν ^ 2 * (j / (j + 1)) := by field_simp
      _ ≤ ε * ν ^ 2 := by
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [div_le_one (by positivity)]; linarith
  obtain ⟨ψ, hψ, hE, hM⟩ := exists_test_gram hw horth heig hjm hη
  have hquad := fun c => quad_bound (fun i : Fin j => μ i) hν hμν hη.le (gramE ψ) (gramM a ψ)
    hE hM c
  -- the span of the `ψᵢ`
  set V := Submodule.span ℝ (Set.range ψ)
  have hfun : ∀ c : Fin j → ℝ, (∑ i, c i • ψ i) = fun y => ∑ i, c i * ψ i y := by
    intro c; funext y; simp [Finset.sum_apply]
  have hsumtest : ∀ c : Fin j → ℝ, (fun y => ∑ i, c i * ψ i y) ∈ testFunctions (ball (0 : ℂ) 1) :=
    fun c => by
      rw [← hfun]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hψ i)
  have hmass_pos : ∀ c : Fin j → ℝ, c ≠ 0 →
      0 < ∫ x in ball (0 : ℂ) 1, (a x ^ 2 * (∑ i, c i * ψ i x)) * (∑ i, c i * ψ i x) := by
    intro c hc
    obtain ⟨-, h2, h3⟩ := hquad c
    rw [mass_sum hw hψ]
    have hS : 0 < ∑ i, c i ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
        by_contra h; push_neg at h; exact hc (funext h)
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => c i ^ 2)
        (fun i _ => sq_nonneg (c i)) (Finset.mem_univ i))
    have := mul_le_mul_of_nonneg_right hη1 hS.le
    have hν2 : 0 < ν ^ 2 * ∑ i, c i ^ 2 := by positivity
    nlinarith
  have hli : LinearIndependent ℝ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra h
    push_neg at h
    obtain ⟨i, hi⟩ := h
    have hc0 : c ≠ 0 := fun h0 => hi (by rw [h0]; rfl)
    have := hmass_pos c hc0
    rw [hfun] at hc
    have hz : ∀ x, ∑ i, c i * ψ i x = 0 := fun x => congrFun hc x
    simp [hz] at this
  have hVle : V ≤ testFunctions (ball 0 1) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hψ i
  have hVdim : Module.finrank ℝ V = j := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  calc minmax (testFunctions (ball 0 1)) (wRayleigh (fun η => a η ^ 2)) j
      ≤ ⨆ (u : ℂ → ℝ) (_ : u ∈ V) (_ : u ≠ 0), wRayleigh (fun η => a η ^ 2) u := by
        unfold minmax
        exact iInf_le_of_le V (iInf_le_of_le hVle (iInf_le_of_le hVdim le_rfl))
    _ ≤ ENNReal.ofReal (1 / ν) + ε := by
        refine iSup_le fun u => iSup_le fun hu => iSup_le fun hu0 => ?_
        obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
        have hc0 : c ≠ 0 := by rintro rfl; apply hu0; simp
        rw [hfun] at hu0 ⊢
        obtain ⟨h1, h2, h3⟩ := hquad c
        have hMpos := hmass_pos c hc0
        unfold wRayleigh
        rw [dirichletEnergy_test (hsumtest c), massW_test hw (hsumtest c),
          ← ENNReal.ofReal_div_of_pos hMpos, energy_sum hψ, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add (by positivity) hε'.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ hMpos, mass_sum hw hψ]
        rw [mass_sum hw hψ] at hMpos
        set X := ∑ i, c i ^ 2 * μ i ^ 2
        set S := ∑ i, c i ^ 2
        set QE := ∑ i, ∑ l, c i * c l * gramE ψ i l
        set QM := ∑ i, ∑ l, c i * c l * gramM a ψ i l
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
        -- `QE ≤ X/ν + ηjS ≤ (1/ν + ε)(X - ηjS) ≤ (1/ν + ε) QM`
        have k1 : η * j * S * (1 + 1 / ν + ε) ≤ ε * X := by
          calc η * j * S * (1 + 1 / ν + ε) = (η * j * (1 + 1 / ν + ε)) * S := by ring
            _ ≤ ε * ν ^ 2 * S := mul_le_mul_of_nonneg_right hη2 hS0
            _ ≤ ε * X := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hε'.le
        have k2 : X / ν + η * j * S ≤ (1 / ν + ε) * (X - η * j * S) := by
          have : X / ν = 1 / ν * X := by ring
          nlinarith
        have k3 : (1 / ν + ε) * (X - η * j * S) ≤ (1 / ν + ε) * QM :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
