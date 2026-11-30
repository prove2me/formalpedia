-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.EmbedsBy.affine_and_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:23:52.433417+00:00
-- url     : https://prove2.me/submissions/932bb5de-e287-4734-91a9-2051cee53e26

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_32.hex_b0.Thm_P2M_GlobalTheory_AmpleSpan_gs_sum__9b55f2a6bb42
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_50.hex_4f.Thm_GlobalTheory_AmpleSpan_exists_chart_of_mem
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_AmpleSpan_isRatio_of_gs
import Theorems.hex_da.hex_f9.Thm_GlobalTheory_AmpleSpan_exists_isRatio
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_b3.hex_ff.Thm_GlobalTheory_AmpleSpan_gs_const
import Theorems.hex_fe.hex_24.Thm_GlobalTheory_AmpleSpan_ker_sup_span_eq_top
import Theorems.hex_31.hex_0e.Thm_GlobalTheory_AmpleSpan_isCompact_nonzeroLocus
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
namespace GlobalTheory.AmpleSpan
namespace EmbedsBy
theorem _root_.solution {f : X ⟶ Y} [IsAffine Y] [UniversallyClosed f] {H : LB X}
    {ι κ : Type} [Fintype ι] [Finite κ] {s : κ → LB.Sec H} (hs : EmbedsBy f s) {t : ι → LB.Sec H}
    (hst : ∀ j, InSpan f t (s j)) (t₀ : LB.Sec H) :
    IsAffineOpen (nonzeroLocus t₀) ∧ ∀ r : ι → Γ(X, nonzeroLocus t₀),
      (∀ l, IsRatio (t l) t₀ (r l)) → Function.Surjective
        (MvPolynomial.eval₂Hom (f.appLE ⊤ (nonzeroLocus t₀) le_top).hom r) := by
  obtain ⟨hcov, hs⟩ := hs
  choose haff rs hrs hsurj using hs
  choose c hc using hst
  have hD := isCompact_nonzeroLocus s hcov haff t₀
  choose σ hσ using fun j => exists_isRatio t₀ (s j)
  have main : ∀ r : ι → Γ(X, nonzeroLocus t₀), (∀ l, IsRatio (t l) t₀ (r l)) →
      IsAffineOpen (nonzeroLocus t₀) ∧ Function.Surjective
        (MvPolynomial.eval₂Hom (f.appLE ⊤ (nonzeroLocus t₀) le_top).hom r) := by
    intro r hr
    have top := ker_sup_span_eq_top f t s hcov c hc t₀ hD r hr
    set ψ := MvPolynomial.eval₂Hom (f.appLE ⊤ (nonzeroLocus t₀) le_top).hom r with hψ
    set lam : κ → MvPolynomial ι Γ(Y, ⊤) := fun j => ∑ l, MvPolynomial.C (c j l) * MvPolynomial.X l
      with hlam
    have hρ : ∀ j, IsRatio (s j) t₀ (ψ (lam j)) := fun j => isRatio_of_gs fun x hx => by
      obtain ⟨k, hk⟩ := exists_chart_of_mem t₀ hx
      refine ⟨k, hk, ?_⟩
      rw [hc, gs_sum' (𝟙 X) x _ hk, hlam, map_sum, gs_sum' (𝟙 X) x _ hx, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hψ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', gs_mul (𝟙 X) x _ hk,
        gs_mul (𝟙 X) x _ hx, gs_const f _ (𝟙 X) x hk, gs_const f _ (𝟙 X) x hx,
        (hr l).gs (𝟙 X) x hx hk, mul_assoc]
    have hbo : ∀ j, X.basicOpen (ψ (lam j)) = X.basicOpen (σ j) := fun j => by
      rw [(hρ j).basicOpen, (hσ j).basicOpen, inf_comm]
    have hA : IsAffineOpen (nonzeroLocus t₀) := by
      refine isAffineOpen_of_isAffineOpen_basicOpen _ (Set.range fun j => ψ (lam j)) ?_ ?_
      · have := congrArg (Ideal.map ψ) top
        rw [Ideal.map_sup, Ideal.map_top, Ideal.map_span, ← Set.range_comp,
          (Ideal.map_eq_bot_iff_le_ker ψ).2 le_rfl, bot_sup_eq] at this
        exact this
      · rintro _ ⟨j, rfl⟩
        rw [hbo]
        exact (haff j).basicOpen _
    refine ⟨hA, fun x₀ => ?_⟩
    have loc : ∀ j, ∃ n, ψ (lam j) ^ n * x₀ ∈ ψ.range := fun j => by
      have hV : X.basicOpen (σ j) ≤ nonzeroLocus t₀ := (hbo j).ge.trans (X.basicOpen_le _)
      have hV' : X.basicOpen (σ j) ≤ nonzeroLocus (s j) := X.basicOpen_le _
      let θ : MvPolynomial ι Γ(Y, ⊤) →+* Γ(X, X.basicOpen (σ j)) := (resG X hV).comp ψ
      have rat : ∀ (w : LB.Sec H) (a : Γ(X, nonzeroLocus (s j))) (b : Γ(X, nonzeroLocus t₀)),
          IsRatio w (s j) a → IsRatio w t₀ b → θ (lam j) * resG X hV' a = resG X hV b :=
        fun w a b ha hb => fn_ext fun x hx => by
          obtain ⟨k, hk⟩ := exists_chart_of_mem t₀ (hV hx)
          refine ((mem_nonzeroLocus_iff_gs t₀ (𝟙 X) x hk).1 (hV hx)).mul_right_cancel ?_
          rw [gs_mul (𝟙 X) x _ hx, gs_res (𝟙 X) x _ hx, gs_res (𝟙 X) x _ hx,
            ← hb.gs (𝟙 X) x (hV hx) hk, ha.gs (𝟙 X) x (hV' hx) hk, (hρ j).gs (𝟙 X) x (hV hx) hk]
          have : gs (𝟙 X) x _ (θ (lam j)) = gs (𝟙 X) x _ (ψ (lam j)) := gs_res (𝟙 X) x hV hx _
          rw [this]; ring
      have one : θ (lam j) * resG X hV' (σ j) = 1 :=
        (rat t₀ (σ j) 1 (hσ j) (fun k => by rw [map_one, one_mul])).trans (map_one _)
      have poly : ∀ p, ∃ n a, θ (lam j) ^ n * resG X hV' (MvPolynomial.eval₂Hom
          (f.appLE ⊤ (nonzeroLocus (s j)) le_top).hom (rs j) p) = θ a := fun p => by
        induction p using MvPolynomial.induction_on with
        | C b =>
          refine ⟨0, MvPolynomial.C b, fn_ext fun x hx => ?_⟩
          rw [pow_zero, one_mul, MvPolynomial.eval₂Hom_C, gs_res (𝟙 X) x _ hx,
            gs_const f _ (𝟙 X) x (hV' hx)]
          refine Eq.symm ((gs_res (𝟙 X) x hV hx _).trans ?_)
          rw [hψ, MvPolynomial.eval₂Hom_C, gs_const f _ (𝟙 X) x (hV hx)]
        | add p q hp hq =>
          obtain ⟨n, a, ha⟩ := hp
          obtain ⟨m, b, hb⟩ := hq
          refine ⟨n + m, lam j ^ m * a + lam j ^ n * b, ?_⟩
          rw [map_add, map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
          ring
        | mul_X p i hp =>
          obtain ⟨n, a, ha⟩ := hp
          refine ⟨n + 1, a * lam i, ?_⟩
          have e : θ (lam j) * resG X hV' (rs j i) = θ (lam i) := rat (s i) _ _ (hrs j i) (hρ i)
          rw [map_mul, map_mul, map_mul, MvPolynomial.eval₂Hom_X', ← ha, ← e]
          ring
      haveI := (haff j).isLocalization_basicOpen (σ j)
      obtain ⟨m, y, hy⟩ := IsLocalization.Away.surj (σ j) (resG X hV x₀)
      obtain ⟨p, rfl⟩ := hsurj j y
      obtain ⟨n, a, ha⟩ := poly p
      have hy' : resG X hV x₀ * resG X hV' (σ j) ^ m = resG X hV' (MvPolynomial.eval₂Hom
          (f.appLE ⊤ (nonzeroLocus (s j)) le_top).hom (rs j) p) := hy
      have z : resG X hV (ψ (lam j) ^ n * x₀ - ψ (lam j ^ m * a)) = 0 := by
        change (resG X hV) (_ - _) = 0
        rw [map_sub, map_mul, map_pow]
        change θ (lam j) ^ n * _ - θ (lam j ^ m * a) = 0
        rw [map_mul, map_pow, ← ha, ← hy']
        have := congrArg (· ^ m) one
        simp only [mul_pow, one_pow] at this
        linear_combination (-(θ (lam j) ^ n * resG X hV x₀)) * this
      obtain ⟨k, hk⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X hA
        (ψ (lam j) ^ n * x₀ - ψ (lam j ^ m * a)) (ψ (lam j)) (fn_ext fun x hx => by
          have hx' : x ∈ X.basicOpen (σ j) := (hbo j).le hx
          have e := congrArg (gs (𝟙 X) x _) z
          rw [gs_res (𝟙 X) x _ hx'] at e
          refine (gs_res (𝟙 X) x (X.basicOpen_le _) hx _).trans (e.trans ?_)
          simp only [gs_eq (𝟙 X) x _ hx, gs_eq (𝟙 X) x _ hx', map_zero])
      refine ⟨k + n, lam j ^ k * (lam j ^ m * a), ?_⟩
      rw [map_mul ψ (lam j ^ k), map_pow]
      linear_combination -hk
    letI : Algebra (MvPolynomial ι Γ(Y, ⊤)) Γ(X, nonzeroLocus t₀) := ψ.toAlgebra
    have := Submodule.mem_of_span_eq_top_of_smul_pow_mem
      (LinearMap.range (Algebra.linearMap (MvPolynomial ι Γ(Y, ⊤)) Γ(X, nonzeroLocus t₀)))
      ((RingHom.ker ψ : Set _) ∪ Set.range lam) (by rw [Ideal.span_union, Ideal.span_eq]; exact top) x₀ (by
        rintro ⟨a, ha | ⟨j, rfl⟩⟩
        · refine ⟨1, 0, ?_⟩
          change ψ 0 = ψ (a ^ 1) * x₀
          rw [pow_one, show ψ a = 0 from ha, map_zero, zero_mul]
        · obtain ⟨n, a, ha⟩ := loc j
          refine ⟨n, a, ?_⟩
          change ψ a = ψ (lam j ^ n) * x₀
          rw [map_pow, ha])
    exact this
  choose r hr using fun l => exists_isRatio (t l) t₀
  exact ⟨(main r hr).1, fun r hr => (main r hr).2⟩
end EmbedsBy
end GlobalTheory.AmpleSpan
