-- Prove2me | solution 1 for Complex.mvBeta_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:48:45.61983+00:00
-- url     : https://prove2.me/submissions/d4755abd-b95f-4ede-a675-777e04b6ac4e

module
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c4.hex_50.Def_Dirichlet_Beta_Complex
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
public import Theorems.hex_8c.hex_f8.Thm_Complex_integrableOn_mvBetaMonomial
public import Theorems.hex_3a.hex_c5.Thm_Complex_prod_cpow_stdSimplexCoordMap_scale
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_a5.hex_4d.Thm_MeasureTheory_Measure_stdSimplexMeasure_unique
public import Theorems.hex_2f.hex_7b.Thm_MeasureTheory_integral_stdSimplex_split_at
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
namespace Complex
theorem _root_.solution {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    mvBeta b = ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, ∏ i, (u i : ℂ) ^ (b i - 1) ∂stdSimplexMeasure := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
      cases isEmpty_or_nonempty ι with
      | inl hι =>
          let _ := hι
          simp [mvBeta, stdSimplexMeasure_empty]
      | inr hι =>
          let _ := hι
          cases subsingleton_or_nontrivial ι with
          | inl hsub =>
              let : Unique ι :=
                ⟨⟨Classical.choice hι⟩, fun a => hsub.elim _ _⟩
              rw [mvBeta, stdSimplexMeasure_unique, MeasureTheory.setIntegral_dirac]
              have hG : Gamma (b default) ≠ 0 := Gamma_ne_zero_of_re_pos (hb default)
              simp [hG, Convexity.StdSimplex.coordinateSet]
          | inr hnontrivial =>
              let _ := hnontrivial
              let i : ι := Classical.choice hι
              let b' : {j : ι // j ≠ i} → ℂ := fun j => b j
              have hb' : b' ∈ mvBetaConvergent := fun j => hb j
              have hcard : Fintype.card {j : ι // j ≠ i} < n := by
                rw [← hn, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
                exact Nat.sub_one_lt (Fintype.card_pos_iff.mpr hι).ne'
              have hih := ih _ hcard (ι := {j : ι // j ≠ i}) hb'
              rw [integral_stdSimplex_split_at i _ (integrableOn_mvBetaMonomial b hb)]
              let c : ℂ := ∑ q : {j : ι // j ≠ i}, b q
              have hrest_nonempty : Nonempty {j : ι // j ≠ i} := by
                obtain ⟨j, hji⟩ := exists_ne i
                exact ⟨⟨j, hji⟩⟩
              have hc : 0 < c.re := by
                dsimp only [c]
                change 0 < Complex.reCLM (∑ q : {j : ι // j ≠ i}, b q)
                rw [map_sum Complex.reCLM b' Finset.univ]
                exact Finset.sum_pos (fun q _ => hb q) Finset.univ_nonempty
              have hinner : ∀ t ∈ Set.Ico (0 : ℝ) 1,
                  (∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
                    ∏ k, ((stdSimplexCoordMap i (fun q ↦ (1 - t) * v q) k : ℝ) : ℂ) ^
                      (b k - 1) ∂stdSimplexMeasure) =
                    (t : ℂ) ^ (b i - 1) *
                      (1 - t : ℂ) ^ (∑ q : {j : ι // j ≠ i}, (b q - 1)) * mvBeta b' := by
                intro t ht
                calc
                  _ = ∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
                      ((t : ℂ) ^ (b i - 1) *
                        (1 - t : ℂ) ^ (∑ q : {j : ι // j ≠ i}, (b q - 1))) *
                        ∏ q, (v q : ℂ) ^ (b q - 1) ∂stdSimplexMeasure := by
                          apply setIntegral_congr_fun (Convexity.StdSimplex.isClosed_coordinateSet ℝ _).measurableSet
                          intro v hv
                          exact prod_cpow_stdSimplexCoordMap_scale i b ht hv
                  _ = ((t : ℂ) ^ (b i - 1) *
                        (1 - t : ℂ) ^ (∑ q : {j : ι // j ≠ i}, (b q - 1))) *
                      ∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
                        ∏ q, (v q : ℂ) ^ (b q - 1) ∂stdSimplexMeasure := by
                          rw [MeasureTheory.integral_const_mul]
                  _ = _ := by rw [← hih rfl]
              have hcard_rest : Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by
                rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
              have hcard_two : 2 ≤ Fintype.card ι := Fintype.one_lt_card
              have hexp : ((Fintype.card ι - 2 : ℕ) : ℂ) +
                  (∑ q : {j : ι // j ≠ i}, (b q - 1)) = c - 1 := by
                have hcast_rest : (Fintype.card {j : ι // j ≠ i} : ℂ) =
                    (Fintype.card ι : ℂ) - 1 := by
                  rw [hcard_rest, Nat.cast_sub (by omega)]
                  norm_num
                have hcast_two : ((Fintype.card ι - 2 : ℕ) : ℂ) =
                    (Fintype.card ι : ℂ) - 2 := by
                  rw [Nat.cast_sub hcard_two]
                  norm_num
                simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                  nsmul_eq_mul, mul_one, c]
                rw [hcast_rest, hcast_two]
                ring
              have houter : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
                  ((1 - t) ^ (Fintype.card ι - 2)) •
                      (∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
                        ∏ k, ((stdSimplexCoordMap i
                          (fun q ↦ (1 - t) * v q) k : ℝ) : ℂ) ^ (b k - 1)
                          ∂stdSimplexMeasure) =
                    ((t : ℂ) ^ (b i - 1) * (1 - t : ℂ) ^ (c - 1)) * mvBeta b' := by
                filter_upwards [ae_restrict_of_ae
                    (Ico_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1)),
                  ae_restrict_mem (μ := volume) measurableSet_Icc] with t heq htIcc
                have ht : t ∈ Set.Ico (0 : ℝ) 1 := heq.mpr htIcc
                rw [hinner t ht]
                have hbase : ((1 - t : ℝ) : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht.2.ne')
                have hbase' : (1 - (t : ℂ)) ≠ 0 := by
                  intro hz
                  apply ht.2.ne
                  exact_mod_cast (sub_eq_zero.mp hz).symm
                rw [Complex.real_smul, Complex.ofReal_pow, ← Complex.cpow_natCast]
                push_cast
                calc
                  ((1 - t : ℂ) ^ ((Fintype.card ι - 2 : ℕ) : ℂ) *
                      (((t : ℂ) ^ (b i - 1) *
                        (1 - t : ℂ) ^ (∑ q : {j : ι // j ≠ i}, (b q - 1))) *
                          mvBeta b')) =
                      (t : ℂ) ^ (b i - 1) *
                        ((1 - t : ℂ) ^ ((Fintype.card ι - 2 : ℕ) : ℂ) *
                          (1 - t : ℂ) ^
                            (∑ q : {j : ι // j ≠ i}, (b q - 1))) * mvBeta b' := by ring
                  _ = _ := by
                    rw [← Complex.cpow_add _ _ hbase', hexp]
              rw [integral_congr_ae houter]
              rw [integral_mul_const]
              have hbeta :
                  (∫ t in Set.Icc (0 : ℝ) 1,
                    (t : ℂ) ^ (b i - 1) * (1 - t : ℂ) ^ (c - 1)) =
                    betaIntegral (b i) c := by
                rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one,
                  integral_Icc_eq_integral_Ioc]
              rw [hbeta, betaIntegral_eq_Gamma_mul_div _ _ (hb i) hc]
              have hGc : Gamma c ≠ 0 := Gamma_ne_zero_of_re_pos hc
              have hGsum : Gamma (b i + c) ≠ 0 :=
                Gamma_ne_zero_of_re_pos (by simpa using add_pos (hb i) hc)
              have hGc' : Gamma (∑ q : {j : ι // j ≠ i}, b q) ≠ 0 := by
                simpa [c] using hGc
              have hGsum' : Gamma (b i + ∑ q : {j : ι // j ≠ i}, b q) ≠ 0 := by
                simpa [c] using hGsum
              dsimp only [mvBeta, b', c]
              rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
                Fintype.sum_eq_add_sum_subtype_ne b i]
              field_simp [hGc', hGsum']
end Complex
