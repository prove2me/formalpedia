-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_T0_Data_h_ind__09fde6170a99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:54:01.980504+00:00
-- url     : https://prove2.me/submissions/f60c9984-5878-4a2f-8c4a-57ce48414aea

import Definitions.hex_ec.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDD
import Definitions.hex_df.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IntNsg
import Definitions.hex_a9.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_LogHeightGeneratorLowerBound
import Definitions.hex_d9.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IntegralLeOfAeLeAffine
import Definitions.hex_82.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_LogNormNonneg
import Definitions.hex_89.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDE
import Theorems.hex_60.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_exists_smul_eq
import Theorems.hex_39.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_Hgt_indep
import Theorems.hex_6e.hex_d1.Thm_P2M_ReciprocityTheory_ChartRestriction_G_T0_Data_Hgt_pow__5806f9ec6fcd
import Theorems.hex_35.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_wx_mem
import Theorems.hex_40.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_intOK_of
import Theorems.hex_dd.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_weight_double_eq_scaled_line
import Theorems.hex_90.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_weight_sum_eq_scaled_line
import Theorems.hex_c6.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_degree_multiplier_pos
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_5d.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_AH_smul
import Theorems.hex_28.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_HgtMM_eq_AH
import Theorems.hex_df.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_Hgt_mul
import Theorems.hex_e5.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_good_primes_properties
import Theorems.hex_6a.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_hint_be_eq
import Theorems.hex_21.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_hint_one_le_U
import Theorems.hex_01.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_int_Nsg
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
theorem _root_.solution (hd : d.AxH 𝒜) (h : d.S1) (hI2be : d.HeightIntegralBoundEstimate) :
    (∀ (G : WT) (ta ta' : ∀ c, A c),
      G ∈ ({d.wL, d.n1 • d.wde, (2 : ℕ) • d.G1, d.wF, d.G2} : Set WT) →
      (∀ c, ta c ∈ 𝒜 c G ∧ ta c ≠ 0) → (∀ c, ta' c ∈ 𝒜 c G ∧ ta' c ≠ 0) →
      d.Hgt h G ta = d.Hgt h G ta') ∧
    (∀ f f' : ∀ c, A c, (∀ c, f c ∈ 𝒜 c d.wL ∧ f c ≠ 0) → (∀ c, f' c ∈ 𝒜 c d.wL ∧ f' c ≠ 0) →
      d.HgtMM h f = d.HgtMM h f') ∧
    (∀ x : Fin (d.N + 1) → K, (∀ c, d.wx x c ≠ 0) →
      (d.n1 : ℝ) * d.Hgt h ((2 : ℕ) • d.G1) d.ta1 + 2 * d.Hgt h (d.n1 • d.wde) d.et =
        2 * d.n1 * d.Hgt h d.wL (d.wx x)) ∧
    (∀ (x : Fin (d.N + 1) → K) (ta' : ∀ c, A c), (∀ c, d.wx x c ≠ 0) →
      (∀ c, ta' c ∈ 𝒜 c d.wF ∧ ta' c ≠ 0) →
      d.Hgt h d.wF ta' + d.Hgt h d.G2 d.ta2 = (d.D + 4) * d.Hgt h d.wL (d.wx x)) := by
  have hmemS : ∀ G, G ∈ ({d.wL, d.n1 • d.wde, (2 : ℕ) • d.G1, d.wF, d.G2} : Set WT) → True :=
    fun _ _ => trivial
  refine ⟨fun G ta ta' hG hta hta' => d.Hgt_indep hd h G ta ta' hta hta'
      (d.intOK_of hd h hI2be G hG ta hta) (d.intOK_of hd h hI2be G hG ta' hta'), ?_, ?_, ?_⟩
  · intro f f' hf hf'
    choose a ha hae using fun c => d.exists_smul_eq hd (hf c).1 (hf c).2 (hf' c).1 (hf' c).2
    have he : f' = fun c => a c • f c := funext fun c => (hae c).symm
    subst he
    have hbe : ∀ c P, d.be c P ≠ 0 := fun c P => by
      rw [d.hint_be_eq hd c P]
      exact (mul_pos (hd.nrm_pos c P (hd.w_mem (d.jc c) c) (hd.w_base c))
        (by linarith [d.hint_one_le_U hd c P])).ne'
    have hOs : ∀ c v, d.admitted c v →
        ((d.ordMM c v (a c • f c) : ℤ) : WithTop ℤ) = v (a c) + (d.ordMM c v (f c) : WithTop ℤ) := by
      intro c v hv
      have e := hd.ord_smul c v hv (a c) (hf c).1 (hf c).2 (ha c)
      have hvt : v (a c) ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact ha c
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hvt
      rw [← hk] at e ⊢
      unfold ordMM
      norm_cast at e ⊢
      omega
    have hOfin : ∀ c (g : A c), g ∈ 𝒜 c d.wL → g ≠ 0 →
        {v | d.admitted c v ∧ d.ordMM c v g ≠ 0}.Finite := by
      intro c g hg hg0
      refine ((hd.a3' c hg hg0).union (Set.finite_iUnion fun j : {j // d.w j c ≠ 0} =>
        hd.a3' c (hd.w_mem j.1 c) j.2)).subset ?_
      rintro v ⟨hv, hne⟩
      by_contra hcon
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion, not_or, not_exists, not_and,
        not_not] at hcon
      apply hne
      have hne' : Nonempty {j // d.w j c ≠ 0} := ⟨⟨d.jc c, hd.w_base c⟩⟩
      unfold ordMM
      rw [hcon.1 hv]
      have : (fun j : {j // d.w j c ≠ 0} => d.ord c v d.wL (d.w j c)) = fun _ => 0 :=
        funext fun j => hcon.2 j hv
      rw [this, ciInf_const]; rfl
    have hsm : ∀ c, a c • f c ∈ 𝒜 c d.wL ∧ a c • f c ≠ 0 := fun c =>
      ⟨Submodule.smul_mem _ _ (hf c).1, smul_ne_zero (ha c) (hf c).2⟩
    rw [d.HgtMM_eq_AH, d.HgtMM_eq_AH]
    refine (d.AH_smul hd h (fun c v g => d.ordMM c v g) (fun c g P => d.nrm c d.wL g P / d.be c P) f a ha hOs (fun c => hOfin c _ (hf c).1 (hf c).2)
      (fun c => hOfin c _ (hsm c).1 (hsm c).2)
      (fun c => (d.good_primes_properties hd h c).2.2.2 (f c) (hf c).1 (hf c).2)
      (fun c P => by
        rw [hd.nrm_smul c P (a c) (hf c).1 (hf c).2 (ha c), mul_div_assoc])
      (fun c P => div_ne_zero (hd.nrm_pos c P (hf c).1 (hf c).2).ne' (hbe c P))
      (fun c sg => (d.int_Nsg hd h hI2be c sg).2 (f c) (hf c).1 (hf c).2)
      (fun c sg => (d.int_Nsg hd h hI2be c sg).2 _ (hsm c).1 (hsm c).2)).symm
  · intro x hx
    have hw : ∀ c, d.wx x c ∈ 𝒜 c d.wL ∧ d.wx x c ≠ 0 := fun c => ⟨d.wx_mem hd x c, hx c⟩
    have hIw := d.intOK_of hd h hI2be d.wL (by simp) _ hw
    have hn1 := d.degree_multiplier_pos hd
    have ht1 : ∀ c, d.ta1 c ∈ 𝒜 c ((2 : ℕ) • d.G1) ∧ d.ta1 c ≠ 0 := fun c => ⟨hd.firstSectionMem c, hd.firstSectionNeZero c⟩
    have het : ∀ c, d.et c ∈ 𝒜 c (d.n1 • d.wde) ∧ d.et c ≠ 0 := fun c => ⟨hd.et_mem c, hd.et_ne c⟩
    obtain ⟨m1, I1, H1⟩ := d.Hgt_pow' hd h _ d.ta1 ht1 (d.intOK_of hd h hI2be _ (by simp) _ ht1) d.n1 hn1
    obtain ⟨m2, I2, H2⟩ := d.Hgt_pow' hd h _ d.et het (d.intOK_of hd h hI2be _ (by simp) _ het) 2 two_pos
    obtain ⟨m3, I3, H3⟩ := d.Hgt_pow' hd h _ _ hw hIw (2 * d.n1) (by omega)
    obtain ⟨I4, H4⟩ := d.Hgt_mul hd h _ _ _ _ m1 m2 I1 I2
    have m4 : ∀ c, (d.ta1 ^ d.n1 * d.et ^ 2) c ∈ 𝒜 c (d.n1 • ((2 : ℕ) • d.G1) + (2 : ℕ) • (d.n1 • d.wde)) ∧
        (d.ta1 ^ d.n1 * d.et ^ 2) c ≠ 0 := fun c => by
      have := hd.graded c
      rw [Pi.mul_apply]
      exact ⟨SetLike.mul_mem_graded (m1 c).1 (m2 c).1, hd.mul_ne_zero c (m1 c).1 (m2 c).1 (m1 c).2 (m2 c).2⟩
    rw [d.weight_double_eq_scaled_line] at I4 H4 m4
    have := d.Hgt_indep hd h _ _ _ m4 m3 I4 I3
    rw [H4, H1, H2, H3] at this
    push_cast at this
    linarith
  · intro x ta' hx hta'
    have hw : ∀ c, d.wx x c ∈ 𝒜 c d.wL ∧ d.wx x c ≠ 0 := fun c => ⟨d.wx_mem hd x c, hx c⟩
    have hIw := d.intOK_of hd h hI2be d.wL (by simp) _ hw
    have ht2 : ∀ c, d.ta2 c ∈ 𝒜 c d.G2 ∧ d.ta2 c ≠ 0 := fun c => ⟨hd.secondSectionMem c, hd.secondSectionNeZero c⟩
    obtain ⟨m3, I3, H3⟩ := d.Hgt_pow' hd h _ _ hw hIw (d.D + 4) (by omega)
    obtain ⟨I4, H4⟩ := d.Hgt_mul hd h _ _ _ _ hta' ht2 (d.intOK_of hd h hI2be _ (by simp) _ hta')
      (d.intOK_of hd h hI2be _ (by simp) _ ht2)
    have m4 : ∀ c, (ta' * d.ta2) c ∈ 𝒜 c (d.wF + d.G2) ∧ (ta' * d.ta2) c ≠ 0 := fun c => by
      have := hd.graded c
      rw [Pi.mul_apply]
      exact ⟨SetLike.mul_mem_graded (hta' c).1 (ht2 c).1,
        hd.mul_ne_zero c (hta' c).1 (ht2 c).1 (hta' c).2 (ht2 c).2⟩
    rw [d.weight_sum_eq_scaled_line] at I4 H4 m4
    have := d.Hgt_indep hd h _ _ _ m4 m3 I4 I3
    rw [H4, H3] at this
    push_cast at this
    linarith
end ReciprocityTheory.ChartRestriction.G.T0.Data
