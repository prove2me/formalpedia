-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcLinPrimeLe_proof_9359b5e955c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:43:21.033288+00:00
-- url     : https://prove2.me/submissions/99ec9c6a-567b-479f-a245-cd343b5fa5c2

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_cc.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe
import Theorems.hex_63.hex_09.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_thetaHom_apply_68b83cac5cc5
import Theorems.hex_e8.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_theta_eq_zero_3bcbddbe4301
import Theorems.hex_76.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_basis_2e4b34d4d701
import Theorems.hex_26.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_smul_23ad701358a1
import Theorems.hex_37.hex_09.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_eq_zero_of_mem_span_ff07814dd484
import Theorems.hex_a5.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_first_e207aea439ea
import Theorems.hex_9b.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_second_61aadcd9a444
import Theorems.hex_71.hex_99.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_sub_mem_dual_949fb871b5fa
import Theorems.hex_6b.hex_44.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_X_6d8526629de1
import Theorems.hex_9d.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open StackedExceptionalLinearPrimeBound StackedExceptionalFirstGeometric
namespace GroundTheory.Heights₂.Heights
namespace DualStackedExcLinPrimeLe
theorem _root_.solution (hK : DualCotangentKer.Statement) : DualStackedExcLinPrimeLe.Statement := by
  intro K _ _ i F F' T _ _ b b' a _ hlt hcov hab k _ α M hdata P hPp hP hrel
  haveI := hPp
  obtain ⟨ρ, ρ', σ, hρ, -, hσ, hker, hsl', hsl, hα, hM⟩ := hdata
  obtain ⟨c, hc⟩ : ∃ c : T, graphFirst c ∉ P := hrel (Sum.inl ())

  have hnd : (b' c : Fin i → K) ∉ dualLattice F := by
    intro h
    apply hc
    have := hP (linD_mem_base hab (Pi.single c 1) (by rwa [sum_single_smul]))
    rwa [linD_single, fstEmb_X] at this
  have hz : ∀ μ : 𝓞 K, ρ μ = 0 → algebraMap (𝓞 K) K μ • (b' c : Fin i → K) ∈ dualLattice F := by
    intro μ hμ
    have := hsl' μ (b' c) ⟨_, smul_mem_dual F' μ (b' c).2⟩ rfl
    rw [hμ, zero_mul] at this
    exact (hker _).mp this

  let ι : k →+* FracP P := ρ.liftOfSurjective hρ ⟨thetaHom hab hP hc, fun μ hμ => by
    rw [RingHom.mem_ker] at hμ ⊢
    exact theta_eq_zero hab hP μ (hz μ hμ)⟩
  have hι : ∀ μ, ι (ρ μ) = theta P b' c μ := fun μ => RingHom.liftOfSurjective_comp_apply ρ hρ _ μ
  have hxc := toFrac_graphFirst_ne hc
  have hαc : ι (α c) ≠ 0 := by
    refine (map_ne_zero ι).mpr ?_
    rw [hα]
    intro h
    exact hnd ((hker _).mp h)

  have hA : ∀ t, ι (α t) * toFrac P (graphFirst c) = ι (α c) * toFrac P (graphFirst t) := by
    intro t
    obtain ⟨l, hl⟩ := exists_sub_mem_dual hlt hcov (b' c).2 hnd (b' t).2
    have hαt : α t = ρ l * α c := by
      rw [hα, hα]
      have h1 : ρ' (b' t - ⟨_, smul_mem_dual F' l (b' c).2⟩) = 0 := (hker _).mpr hl
      rw [map_sub, sub_eq_zero] at h1
      rw [h1, hsl' l (b' c) _ rfl]
    have hxt : toFrac P (graphFirst t) = theta P b' c l * toFrac P (graphFirst c) := by
      rw [theta_mul hab hP hc l _ (coef_spec b' c l)]
      apply toFrac_eq_of_sub_mem
      have hmem := hP (linD_mem_base hab (Pi.single t 1 - coef b' c l) (by
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, coef_spec, sum_single_smul]
        exact hl))
      rwa [linD_sub, map_sub, linD_single, fstEmb_X] at hmem
    rw [hαt, map_mul, hι, hxt]
    ring

  choose χ hχ using fun j : Fin i => hσ (Pi.single j 1)
  choose μ hμ using fun (t : T) (j : Fin i) => hρ (M t j)
  have hB : ∀ t, toFrac P (graphSecond t) = ∑ j, ι (M t j) * secVal P b (χ j) := by
    intro t
    let ψ : dualLattice F := ∑ j, ⟨algebraMap (𝓞 K) K (μ t j) • (χ j : Fin i → K), smul_mem_dual F _ (χ j).2⟩
    have hσψ : σ ψ = σ (b t) := by
      have hs : ∀ j, σ ⟨algebraMap (𝓞 K) K (μ t j) • (χ j : Fin i → K), smul_mem_dual F _ (χ j).2⟩ =
          M t j • (Pi.single j 1 : Fin i → k) := fun j => by
        rw [hsl (μ t j) (χ j) _ rfl, hμ, hχ]
      rw [map_sum, Finset.sum_congr rfl fun j _ => hs j, ← hM t]
      funext j'
      simp [Pi.single_apply]
    have h0 := secVal_eq_zero_of_mem_span (P := P) (b := b) hab hP hc ρ hz
      (hK K i F T b k ρ σ hρ hσ hsl (b t - ψ) (by rw [map_sub, hσψ, sub_self]))
    rw [map_sub, sub_eq_zero, secVal_basis] at h0
    rw [h0, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [secVal_smul hab hP hc (μ t j) (χ j) _ rfl, ← hμ t j, hι, thetaHom_apply]

  have hg : (eval₂Hom ι fun o => Option.elim o (toFrac P (graphFirst c) / ι (α c))
      fun j => secVal P b (χ j)).comp (linPointMap α M) = toFrac P := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int (((eval₂Hom ι fun o => Option.elim o
        (toFrac P (graphFirst c) / ι (α c)) fun j => secVal P b (χ j)).comp (linPointMap α M)).comp C)
        ((toFrac P).comp C)) r
    · rintro ⟨(⟨⟩ | ⟨⟩), (t : T)⟩
      · show eval₂Hom _ _ (linPointMap α M (graphFirst t)) = toFrac P (graphFirst t)
        rw [LinPrimeExample.linPointMap_first, map_mul, eval₂Hom_C, eval₂Hom_X']
        simp only [Option.elim]
        rw [← mul_div_assoc, hA t, mul_div_cancel_left₀ _ hαc]
      · show eval₂Hom _ _ (linPointMap α M (graphSecond t)) = toFrac P (graphSecond t)
        rw [LinPrimeExample.linPointMap_second, map_sum, hB t]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, eval₂Hom_C, eval₂Hom_X']
        rfl
  intro f hf
  rw [linPrime, RingHom.mem_ker] at hf
  rw [← toFrac_eq_zero P, ← hg, RingHom.comp_apply, hf, map_zero]
end DualStackedExcLinPrimeLe
end GroundTheory.Heights₂.Heights
