-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.green_small_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:24:21.880759+00:00
-- url     : https://prove2.me/submissions/ec53a68a-3abd-4eb1-b29d-7c7453a55929

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_7c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BdryIsAnalyticSubsetInteriorEmpty
import Definitions.hex_ad.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHoldsStatement
import Definitions.hex_c4.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformEnergyBoundOfSectionStatement
import Definitions.hex_ac.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedMeasureConvergenceSnc
import Theorems.hex_8b.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Giv_levi_rsmul_eq
import Theorems.hex_b7.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPosPot_rsmul
import Theorems.hex_0e.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Giv_levi_le_of_psh
import Theorems.hex_a9.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPsh_congr
import Theorems.hex_dd.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isSection_pull
import Theorems.hex_ea.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailLogBound_mono
import Theorems.hex_c0.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Giv_le_of_ell_le
import Theorems.hex_05.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Giv_ell_le_of_le
import Theorems.hex_f7.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tail_mixed
import Theorems.hex_53.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPosPot_pull_of_half
import Theorems.hex_67.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Giv_bdry_isAnalyticSubset_interior_empty
import Theorems.hex_bd.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPsh_pull
import Theorems.hex_47.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Giv_smoothOn_pull
import Theorems.hex_f9.hex_bf.Thm_GlobalTheory_T_uniform_restriction_statement_holds
import Theorems.hex_23.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_isPosPot_186652998a19
import Theorems.hex_8a.hex_a6.Thm_ReciprocityTheory_AnForm_M_SimpleNormalCrossingSliceCharts_isClosed_divisorComponent
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_5c.hex_21.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_isClosed_bdry
import Theorems.hex_9f.hex_79.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_congr
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
import Theorems.hex_9b.hex_09.Thm_ReciprocityTheory_AnForm_P_tail_chern_bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit (UIData KaehlerForm TailLogBound greenEp secNorm potForm
  mixedForms restForms restrictForms curForms IsSmoothPotForm IsBoundedPotForm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (hUI : GroundTheory.Heights₂.Heights.AnalyticLimit.UniformIntegrability.Statement)
    (hTB : TailBoundStatement) {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas (e + 1) X) (Θ L : LocPot X) (s : X → X → ℂ) {n : ℕ} (m : Fin n → ℕ)
    (W : Fin n → Set X) (hΘ : IsPotential A Θ) (hpos : IsPosPot A Θ) (hL : IsPotential A L)
    (hs : IsSection A L s) (hsnc : IsSNC A L s m W) (hnorm : ∀ y, logNormSec L s y ≤ 0)
    (L' : LocPot X) (v : X → X → ℂ) (Dg : Set X) (hL' : IsPotential A L') (hv : IsSection A L' v)
    (hsncv : IsSNC A L' v ![1] ![Dg])
    (hsncsv : IsSNC A (L + L') (fun x y => s x y * v x y) (Fin.snoc m 1) (Fin.snoc W Dg))
    (thS : Fin (e + 1) → LocPot X) (uS : Fin (e + 1) → ℝ → X → ℝ) (limS : Fin (e + 1) → X → ℝ)
    (Cc C₁ t₁ : ℝ) (hC₁ : 0 ≤ C₁) (ht₁ : 0 < t₁)
    (hpot : ∀ a, IsPotential A (thS a)) (hposS : ∀ a, IsPosPot A (thS a))
    (hhalf : ∀ a, IsPsh A (thS a + Θ.rsmul (-(1 / 2)))) (hsub : ∀ a x, (thS a).U x ⊆ Θ.U x)
    (hfam : ∀ a t, 0 < t → t ≤ t₁ → A.Smooth (uS a t) ∧ IsPsh A (thS a + LocPot.ofFun (uS a t)) ∧
      (∀ y, uS a t y ≤ 0) ∧ ∀ y ∉ bdry s, -C₁ * Real.log (rW L s y) ≤ uS a t y)
    (hlim : ∀ a t, 0 < t → t ≤ t₁ → ∀ y ∉ bdry s, limS a y ≤ uS a t y)
    (hnear : ∀ a t, 0 < t → t ≤ t₁ → ∀ y ∉ bdry s, rW L s y ≤ ell t →
      uS a t y ≤ limS a y + t ^ (1 / 3 : ℝ) + errE Cc t)
    (hmono : ∀ a t t', 0 < t → t ≤ t' → t' ≤ t₁ → ∀ y, uS a t y ≤ uS a t' y + Cc * errE Cc t')
    (η : ℝ) (hη : 0 < η) :
    ∃ ε₀ t₃ : ℝ, 0 < ε₀ ∧ 0 < t₃ ∧ t₃ ≤ t₁ ∧ ∀ ε t : ℝ, 0 < ε → ε ≤ ε₀ → 0 < t → t ≤ t₃ →
      mInt A (fun i => potForm (thS i) (uS i t)) (greenEp L' v ε) ≤ η := by
  classical
  obtain ⟨B, hB, n', m', W', hΘB, hposB, hsncB⟩ :=
    GlobalTheory.T.uniform_restriction_statement_holds A Θ L s m W hΘ hpos hL hs L' v Dg hL' hv hsncv hsncsv
  haveI : CompactSpace Dg := isCompact_iff_compactSpace.mp
    (show IsClosed Dg from SimpleNormalCrossingSliceCharts.isClosed_divisorComponent A L' v ![1] ![Dg] hsncv 0).isCompact
  have hLB : IsPotential B (L.pullback Subtype.val hB.1) := isPotentialPullback A B _ hB L hL
  have hsB : IsSection B (L.pullback Subtype.val hB.1) (fun x y => s x.1 y.1) :=
    isSection_pull hB hs
  have hK := fun a => tail_chern_bound A Θ (thS a) hΘ hpos (hpot a)
  choose K hK0 hK1 hK2 using hK
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = ∑ a, K a + 1 := ⟨_, rfl⟩
  have hKpos : 0 < Kt := by
    have : 0 ≤ ∑ a, K a := Finset.sum_nonneg fun a _ => hK0 a
    linarith
  have hKa : ∀ a, K a ≤ Kt := fun a => by
    have : K a ≤ ∑ a, K a :=
      Finset.single_le_sum (f := K) (fun i _ => hK0 i) (Finset.mem_univ a)
    linarith
  let Om : KaehlerForm A := ⟨Θ.rsmul Kt, isPotentialRsmul A Kt Θ hΘ,
    isPosPot_rsmul A Θ hΘ hpos hKpos⟩
  have hOmB : IsPosPot B (Om.pot.pullback Subtype.val hB.1) :=
    isPosPot_rsmul B _ hΘB hposB hKpos
  obtain ⟨CE₁, hCE₁, hT₁⟩ := tail_mixed hTB A L s m W hL hs hsnc hnorm thS Om.pot hpot hposS
    Om.isPot Om.pos C₁ hC₁
  obtain ⟨CE₂, hCE₂, hT₂⟩ := tail_mixed hTB B (L.pullback Subtype.val hB.1)
    (fun x y => s x.1 y.1) m' W' hLB hsB hsncB (fun y => hnorm y.1)
    (fun i => (thS i.castSucc).pullback Subtype.val hB.1) (Om.pot.pullback Subtype.val hB.1)
    (fun i => isPotentialPullback A B _ hB _ (hpot _))
    (fun i => isPosPot_pull_of_half hB Θ _ hΘ (hpot _) hposB (hsub _) (hhalf _))
    (isPotentialPullback A B _ hB _ Om.isPot) hOmB C₁ hC₁
  have hBd := bdry_isAnalyticSubset_interior_empty A L s m W hs hsnc
  have hBdB := bdry_isAnalyticSubset_interior_empty B _ _ m' W' hsB hsncB
  have hYo : IsOpen (bdry s)ᶜ := (LeviFormBoundaryTopology.isClosed_bdry hs).isOpen_compl
  have hsnc1 : IsSNC A L' v (fun _ : Fin 1 => 1) (fun _ : Fin 1 => Dg) := by
    have e1 : (fun _ : Fin 1 => (1 : ℕ)) = ![1] := by
      funext k
      fin_cases k
      rfl
    have e2 : (fun _ : Fin 1 => Dg) = ![Dg] := by
      funext k
      fin_cases k
      rfl
    rw [e1, e2]
    exact hsncv
  have e3 : (Subtype.val ⁻¹' (bdry s)ᶜ : Set Dg)ᶜ = bdry (fun x y : Dg => s x.1 y.1) := by
    ext y
    simp [bdry]
  have hform : ∀ a t, 0 < t → Real.log (1 / t₁) ≤ ell t →
      IsSmoothPotForm A (bdry s)ᶜ (rW L s) Om C₁ (thS a) (uS a t) := by
    intro a t ht hl
    obtain ⟨hsm, hpshu, hle0, hlow⟩ := hfam a t ht (le_of_ell_le ht₁ ht hl)
    have hΘpsh := TailBoundAlt.isPsh_of_isPosPot A _ hpos
    have hSpsh := TailBoundAlt.isPsh_of_isPosPot A _ (hposS a)
    refine ⟨⟨hpot a, ?_, ?_, fun j => (hsm j).mono fun y hy => ⟨hy.1, trivial⟩,
      fun x _ => hle0 x, fun x hx => ?_, fun x k y hy w => hpshu x k y ⟨hy.1, hy.2.2⟩ w,
      Or.inl hsm⟩, hsm⟩
    · intro x k y hy w
      have hyΘ : (A.chart k).symm y ∈ Θ.U x := hy.2.2
      have h1 := levi_le_of_psh A Θ (thS a) hΘ (hpot a) (K a) (hK2 a) x k hy.1 hyΘ hy.2.1.2 w
      have h2 := hΘpsh x k y ⟨hy.1, hyΘ⟩ w
      show 1 * _ ≤ 1 * levi ((Θ.rsmul Kt).φ x ∘ (A.chart k).symm) y w
      rw [levi_rsmul_eq A Θ hΘ Kt x k hy.1 hyΘ, one_mul, one_mul]
      exact h1.trans (mul_le_mul_of_nonneg_right (hKa a) h2)
    · intro x k y hy w
      have hyΘ : (A.chart k).symm y ∈ Θ.U x := hy.2.1.2
      have h2 := hΘpsh x k y ⟨hy.1, hyΘ⟩ w
      have h3 := hSpsh x k y ⟨hy.1, hy.2.2⟩ w
      show -1 * levi ((Θ.rsmul Kt).φ x ∘ (A.chart k).symm) y w ≤ 1 * _
      rw [levi_rsmul_eq A Θ hΘ Kt x k hy.1 hyΘ]
      nlinarith [mul_nonneg hKpos.le h2]
    · have := hlow x hx
      linarith
  let S : UIData e X :=
    { A := A
      Om := Om
      L := L'
      s := v
      nc := 1
      mult := fun _ => 1
      comp := fun _ => Dg
      B := fun _ => B
      L_pot := hL'
      s_sec := hv
      s_snc := hsnc1
      B_holo := fun _ => hB
      Yo := (bdry s)ᶜ
      Yo_open := hYo
      bd_analytic := by rw [compl_compl]; exact hBd.1
      bd_interior := by rw [compl_compl]; exact hBd.2
      bdComp_analytic := fun _ => by rw [e3]; exact hBdB.1
      bdComp_interior := fun _ => by rw [e3]; exact hBdB.2
      r := rW L s
      th := thS
      u := uS
      lim := limS
      C := Cc
      C₁ := C₁
      ell₀ := Real.log (1 / t₁)
      CE := CE₁ + CE₂
      form := hform
      lim_le := fun a t ht hl x hx => hlim a t ht (le_of_ell_le ht₁ ht hl) x hx
      near := fun a t ht hl x hx hr => hnear a t ht (le_of_ell_le ht₁ ht hl) x hx hr
      mono := fun a t t' ht htt hl x =>
        hmono a t t' ht htt (le_of_ell_le ht₁ (ht.trans_le htt) hl) x
      tail := fun b hb t ht hl => by
        have htt := le_of_ell_le ht₁ ht hl
        refine tailLogBound_mono _ _ _ _ (by linarith : CE₁ ≤ CE₁ + CE₂)
          (hT₁ b (by omega) (fun i => uS i t) _ (fun i => (hfam i t ht htt).1)
            (fun i => (hfam i t ht htt).2.1)
            (fun i y hy => ⟨(hfam i t ht htt).2.2.2 y hy, (hfam i t ht htt).2.2.1 y⟩) ?_ ?_)
        · intro i hi x y
          have : mixedForms Om.pot (curForms thS uS t) b i = curForms thS uS t i := if_pos hi
          rw [this]
          rfl
        · intro i hi x y
          have : mixedForms Om.pot (curForms thS uS t) b i = Om.pot := if_neg hi
          rw [this]
      tailComp := fun k b hb t ht hl => by
        have htt := le_of_ell_le ht₁ ht hl
        refine tailLogBound_mono _ _ _ _ (by linarith : CE₂ ≤ CE₁ + CE₂)
          (hT₂ b hb (fun i => uS i.castSucc t ∘ Subtype.val) _
            (fun i => smoothOn_pull hB isOpen_univ (hfam _ t ht htt).1)
            (fun i => ?_)
            (fun i y hy => ⟨(hfam _ t ht htt).2.2.2 y.1 hy, (hfam _ t ht htt).2.2.1 y.1⟩) ?_ ?_)
        · refine isPsh_congr B
            (P := (thS i.castSucc + LocPot.ofFun (uS i.castSucc t)).pullback Subtype.val hB.1)
            (fun x z hz => ⟨hz.1, trivial⟩) (fun x z => rfl)
            (isPsh_pull hB (isPotentialAdd A _ _ (hpot _)
              (isPotential_ofFun A _ (hfam _ t ht htt).1)) (hfam _ t ht htt).2.1)
        · intro i hi x y
          have : restForms Om.pot (curForms thS uS t) b i = curForms thS uS t i.castSucc :=
            if_pos hi
          show (restForms Om.pot (curForms thS uS t) b i).φ x.1 y.1 = _
          rw [this]
          rfl
        · intro i hi x y
          have : restForms Om.pot (curForms thS uS t) b i = Om.pot := if_neg hi
          show (restForms Om.pot (curForms thS uS t) b i).φ x.1 y.1 = _
          rw [this]
          rfl }
  obtain ⟨ε₀, hε₀, t₃, ht₃, h⟩ := hUI S η hη
  refine ⟨ε₀, min t₃ t₁, hε₀, lt_min ht₃ ht₁, min_le_right _ _, fun ε t hε hεle ht htle => ?_⟩
  exact h ε t hε hεle ht (htle.trans (min_le_left _ _))
    (ell_le_of_le ht (htle.trans (min_le_right _ _)))
end GlobalTheory.CompanionTheory.Ar.Giv
