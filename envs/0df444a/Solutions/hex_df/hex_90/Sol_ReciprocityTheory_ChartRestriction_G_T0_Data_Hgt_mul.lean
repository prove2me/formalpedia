-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.Hgt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:37:26.028128+00:00
-- url     : https://prove2.me/submissions/e5a3b916-aa05-457a-b9a4-6e3575a114e5

import Definitions.hex_7f.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDC
import Definitions.hex_ec.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDD
import Theorems.hex_82.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_meanK_add
import Theorems.hex_3d.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_aI_mul_ae
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_27.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_T0_Data_goodP_finite__50a0ff3ed058
import Theorems.hex_c8.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_Hgt_eq_AH
import Theorems.hex_d3.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_aNla_supp
import Theorems.hex_31.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_admissible_of_good_valuation
import Theorems.hex_23.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_admissible_over_prime
import Theorems.hex_e5.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_good_primes_properties
import Theorems.hex_1a.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_la_fin
import Theorems.hex_a6.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_neg_aI
import Theorems.hex_2b.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_places_over_la
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] BlockPoly.translEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed MeasureTheory IsDedekindDomain
  ReciprocityTheory.ChartRestriction.G.T0.HeightMultiplicativity
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (G G' : WT) (f g : ∀ c, A c)
    (hf : ∀ c, f c ∈ 𝒜 c G ∧ f c ≠ 0) (hg : ∀ c, g c ∈ 𝒜 c G' ∧ g c ≠ 0)
    (hIf : d.IntOK G f) (hIg : d.IntOK G' g) :
    d.IntOK (G + G') (f * g) ∧ d.Hgt h (G + G') (f * g) = d.Hgt h G f + d.Hgt h G' g := by
  have hae := fun c sg => d.aI_mul_ae hd h c (hf c).1 (hg c).1 (hf c).2 (hg c).2 sg
  have hI : d.IntOK (G + G') (f * g) := fun c sg => ((hIf c sg).add (hIg c sg)).congr (hae c sg).symm
  refine ⟨hI, ?_⟩

  have hOf := fun c => hd.a3' c (hf c).1 (hf c).2
  have hOg := fun c => hd.a3' c (hg c).1 (hg c).2
  have hla : ∀ la, d.aNla h (fun c v x => d.ord c v (G + G') x) (f * g) la =
      d.aNla h (fun c v x => d.ord c v G x) f la + d.aNla h (fun c v x => d.ord c v G' x) g la := by
    intro la
    unfold aNla
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    have hfin := (d.places_over_la hd h la c).1
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    have hv := (d.admissible_over_prime hd h la c w hw).1
    rw [Pi.mul_apply]
    dsimp only
    rw [hd.ord_mul c _ hv (hf c).1 (hg c).1 (hf c).2 (hg c).2]
    push_cast; ring
  have hsf : (Function.support fun la => d.aNla h (fun c v x => d.ord c v G x) f la * logNorm la).Finite :=
    (Set.finite_iUnion fun c => d.la_fin hd h c (fun v => d.ord c v G (f c)) (hOf c)).subset
    ((Function.support_mul_subset_left _ _).trans (d.aNla_supp hd h (fun c v x => d.ord c v G x) f))
  have hsg : (Function.support fun la => d.aNla h (fun c v x => d.ord c v G' x) g la * logNorm la).Finite :=
    (Set.finite_iUnion fun c => d.la_fin hd h c (fun v => d.ord c v G' (g c)) (hOg c)).subset
    ((Function.support_mul_subset_left (fun la => d.aNla h (fun c v x => d.ord c v G' x) g la)
      logNorm).trans (d.aNla_supp hd h (fun c v x => d.ord c v G' x) g))
  have hN : ∑ᶠ la, d.aNla h (fun c v x => d.ord c v (G + G') x) (f * g) la * logNorm la =
      ∑ᶠ la, d.aNla h (fun c v x => d.ord c v G x) f la * logNorm la +
      ∑ᶠ la, d.aNla h (fun c v x => d.ord c v G' x) g la * logNorm la := by
    rw [← finsum_add_distrib hsf hsg]
    exact finsum_congr fun la => by rw [hla, add_mul]

  have hS : ∀ sg c, ∫ z, (∑ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (d.tOf z)),
      -Real.log (d.nrm c (G + G') ((f * g) c) P)) ∂(blockSphereProb d.D (d.N + 1)) =
      ∫ z, (∑ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (d.tOf z)),
        -Real.log (d.nrm c G (f c) P)) ∂(blockSphereProb d.D (d.N + 1)) +
      ∫ z, (∑ᶠ (P : Ω c →+* ℂ) (_ : P ∈ d.ST c sg (d.tOf z)),
        -Real.log (d.nrm c G' (g c) P)) ∂(blockSphereProb d.D (d.N + 1)) := by
    intro sg c
    have e1 := d.neg_aI (fun c f P => d.nrm c (G + G') f P) c ((f * g) c) sg
    have e2 := d.neg_aI (fun c f P => d.nrm c G f P) c (f c) sg
    have e3 := d.neg_aI (fun c f P => d.nrm c G' f P) c (g c) sg
    simp_rw [e1, e2, e3]
    rw [integral_neg, integral_neg, integral_neg, Pi.mul_apply, integral_congr_ae (hae c sg),
      integral_add (hIf c sg) (hIg c sg)]
    ring

  have hP : ∀ c, ∑ᶠ (p : Ideal (KTp K d.D d.N)) (_ : p ∈ d.HtOne),
      (d.anP h (fun c v x => d.ord c v (G + G') x) c ((f * g) c) p : ℝ) * h0 (d.gen p) =
      ∑ᶠ (p : Ideal (KTp K d.D d.N)) (_ : p ∈ d.HtOne),
        (d.anP h (fun c v x => d.ord c v G x) c (f c) p : ℝ) * h0 (d.gen p) +
      ∑ᶠ (p : Ideal (KTp K d.D d.N)) (_ : p ∈ d.HtOne),
        (d.anP h (fun c v x => d.ord c v G' x) c (g c) p : ℝ) * h0 (d.gen p) := by
    intro c
    rw [finsum_mem_congr rfl (fun p hp => by
      rw [show d.anP h (fun c v x => d.ord c v (G + G') x) c ((f * g) c) p =
          d.anP h (fun c v x => d.ord c v G x) c (f c) p + d.anP h (fun c v x => d.ord c v G' x) c (g c) p from by
        have hfin := d.goodP_finite' hd h c hp
        unfold anP
        rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
          finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w hw
        rw [Set.Finite.mem_toFinset] at hw
        rw [Pi.mul_apply]
        dsimp only
        rw [hd.ord_mul c _ (d.admissible_of_good_valuation hd h c hp hw) (hf c).1 (hg c).1 (hf c).2 (hg c).2]
        ring, Int.cast_add, add_mul])]
    apply finsum_mem_add_distrib'
    · refine ((d.good_primes_properties hd h c).2.2.1 G (f c) (hf c).1 (hf c).2).subset ?_
      rintro p ⟨hp, hp0⟩
      exact ⟨hp, fun h0' => hp0 (by simp only; rw [show d.anP h _ c (f c) p = d.nP h c G (f c) p from rfl, h0']; simp)⟩
    · refine ((d.good_primes_properties hd h c).2.2.1 G' (g c) (hg c).1 (hg c).2).subset ?_
      rintro p ⟨hp, hp0⟩
      exact ⟨hp, fun h0' => hp0 (by simp only; rw [show d.anP h _ c (g c) p = d.nP h c G' (g c) p from rfl, h0']; simp)⟩
  rw [d.Hgt_eq_AH, d.Hgt_eq_AH, d.Hgt_eq_AH]
  unfold AH
  rw [hN]
  simp only [hS, Finset.sum_add_distrib, meanK_add, hP]
  ring
end ReciprocityTheory.ChartRestriction.G.T0.Data
