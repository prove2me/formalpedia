-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.ker_sup_span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:50:27.301432+00:00
-- url     : https://prove2.me/submissions/39c9ec43-ddf9-474e-9f8f-2b42c82c5b9b

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_05.hex_16.Thm_P2M_GlobalTheory_AmpleSpan_gs_sub__06afbcf890e6
import Theorems.hex_32.hex_b0.Thm_P2M_GlobalTheory_AmpleSpan_gs_sum__9b55f2a6bb42
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_AmpleSpan_isUnit_gs_iff
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_50.hex_4f.Thm_GlobalTheory_AmpleSpan_exists_chart_of_mem
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_b3.hex_ff.Thm_GlobalTheory_AmpleSpan_gs_const
import Theorems.hex_2d.hex_73.Thm_P2M_GlobalTheory_AmpleSpan_mem_top__7fc7ec13d89e
import Theorems.hex_d3.hex_68.Thm_GlobalTheory_AmpleSpan_isoSpec_inv_appTop
import Theorems.hex_06.hex_3a.Thm_GlobalTheory_AmpleSpan_exists_hom_spec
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
theorem _root_.solution (f : X ⟶ Y) [IsAffine Y] [UniversallyClosed f] {H : LB X} {ι κ : Type}
    [Fintype ι] (t : ι → LB.Sec H) (s : κ → LB.Sec H) (hcov : ⨆ j, nonzeroLocus (s j) = ⊤)
    (c : κ → ι → Γ(Y, ⊤))
    (hc : ∀ j k, (s j).f k = ∑ l, (f.appLE ⊤ (H.U k) le_top).hom (c j l) * (t l).f k)
    (t₀ : LB.Sec H) (hD : IsCompact (nonzeroLocus t₀ : Set X)) (r : ι → Γ(X, nonzeroLocus t₀))
    (hr : ∀ l, IsRatio (t l) t₀ (r l)) :
    RingHom.ker (MvPolynomial.eval₂Hom (f.appLE ⊤ (nonzeroLocus t₀) le_top).hom r) ⊔
      Ideal.span (Set.range fun j => ∑ l, MvPolynomial.C (c j l) * MvPolynomial.X l) = ⊤ := by
  let P : CommRingCat.{0} := .of (MvPolynomial ι Γ(Y, ⊤))
  let C : Γ(Y, ⊤) ⟶ P := CommRingCat.ofHom MvPolynomial.C
  let ψ : P ⟶ Γ(X, nonzeroLocus t₀) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom (f.appLE ⊤ (nonzeroLocus t₀) le_top).hom r)
  obtain ⟨q, hq, hq'⟩ := exists_hom_spec f (nonzeroLocus t₀) P C ψ
    (CommRingCat.hom_ext (RingHom.ext fun b => MvPolynomial.eval₂Hom_C _ _ b))
  let g : Spec P ⟶ Y := Spec.map C ≫ Y.isoSpec.inv
  let e : P →+* Γ(Spec P, ⊤) := (Scheme.ΓSpecIso P).inv.hom
  have hg : ∀ b, (g.app ⊤).hom b = e (MvPolynomial.C b) := fun b => by
    change g.appTop.hom b = (C ≫ (Scheme.ΓSpecIso P).inv).hom b
    rw [Scheme.ΓSpecIso_inv_naturality, Scheme.Hom.comp_appTop]
    rw [isoSpec_inv_appTop]
  let p₁ := pullback.fst f g
  let p₂ := pullback.snd f g
  let d : ∀ (k : H.ι) (l : ι), Γ(pullback f g, p₁ ⁻¹ᵁ H.U k) := fun k l =>
    (p₁.app _).hom ((t l).f k) -
      (p₂.appLE ⊤ _ le_top).hom (e (MvPolynomial.X l)) * (p₁.app _).hom (t₀.f k)
  have hd : ∀ (Z : Scheme.{0}) (ρ : Z ⟶ pullback f g) (z : Z) k l, p₁ (ρ z) ∈ H.U k →
      gs ρ z _ (d k l) = gs (ρ ≫ p₁) z _ ((t l).f k) -
        gs (ρ ≫ p₂) z ⊤ (e (MvPolynomial.X l)) * gs (ρ ≫ p₁) z _ (t₀.f k) := fun Z ρ z k l h => by
    have h' : ρ z ∈ p₁ ⁻¹ᵁ H.U k := h
    rw [gs_sub' _ _ _ h', gs_mul _ _ _ h', gs_pull _ _ _ _ h, gs_pull _ _ _ _ h, gs_const _ _ _ _ h']
  let O : (pullback f g).Opens := ⨆ kl : H.ι × ι, (pullback f g).basicOpen (d kl.1 kl.2)
  have hC : IsClosed (p₂ '' (O : Set (pullback f g : Scheme))ᶜ) := p₂.isClosedMap _ O.isOpen.isClosed_compl
  have h₁ : ∀ z, q z ∈ p₂ '' (O : Set (pullback f g : Scheme))ᶜ := fun z => by
    let γ := pullback.lift _ _ hq
    have e₁ : γ ≫ p₁ = (nonzeroLocus t₀).ι := pullback.lift_fst _ _ _
    have e₂ : γ ≫ p₂ = q := pullback.lift_snd _ _ _
    refine ⟨γ z, fun hz => ?_, by rw [← e₂]; rfl⟩
    obtain ⟨⟨k, l⟩, hkl⟩ := Opens.mem_iSup.1 hz
    have hk : γ z ∈ p₁ ⁻¹ᵁ H.U k := (pullback f g).basicOpen_le _ hkl
    have hk' : (nonzeroLocus t₀).ι z ∈ H.U k := by rw [← e₁]; exact hk
    have u := (isUnit_gs_iff γ z _ hk _).2 hkl
    rw [hd _ γ z k l hk, e₁, e₂, hq', (hr l).gs _ z z.2 hk'] at u
    have e₃ : ψ.hom (MvPolynomial.X l) = r l := MvPolynomial.eval₂Hom_X' _ _ l
    rw [e₃, sub_self] at u
    exact not_isUnit_zero u
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let x : Spec P := (⟨m, hm.isPrime⟩ : PrimeSpectrum P)
  have hx : x ∈ p₂ '' (O : Set (pullback f g : Scheme))ᶜ := by
    by_contra hx
    obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hC.isOpen_compl
    have hn : IsNilpotent (ψ.hom a) := by
      rw [Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hD, eq_bot_iff]
      intro y hy
      let z : (nonzeroLocus t₀).toScheme := ⟨y, X.basicOpen_le _ hy⟩
      have u := (isUnit_gs_iff (nonzeroLocus t₀).ι z _ z.2 _).2 hy
      rw [← hq', isUnit_gs_iff _ _ _ (mem_top' _)] at u
      refine (hsub ?_ (h₁ z)).elim
      exact (basicOpen_eq_of_affine (R := P) a).le u
    obtain ⟨n, hn⟩ := hn
    refine ha (hm.isPrime.mem_of_pow_mem n (hle (Ideal.mem_sup_left ?_)))
    exact (map_pow _ _ _).trans hn
  obtain ⟨z, hz, hzx⟩ := hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (show p₁ z ∈ ⨆ j, nonzeroLocus (s j) by rw [hcov]; trivial)
  obtain ⟨k, hk⟩ := exists_chart_of_mem _ hj
  have u := (mem_nonzeroLocus_iff_gs (s j) p₁ z hk).1 hj
  have nu : ∀ l, gs p₁ z _ ((t l).f k) - gs p₂ z ⊤ (e (MvPolynomial.X l)) * gs p₁ z _ (t₀.f k) ∈
      IsLocalRing.maximalIdeal _ := fun l hu => by
    have := hd _ (𝟙 _) z k l hk
    rw [Category.id_comp, Category.id_comp] at this
    rw [← this, isUnit_gs_iff (𝟙 _) z _ hk] at hu
    exact hz (Opens.mem_iSup.2 ⟨(k, l), hu⟩)
  have nl : gs p₂ z ⊤ (e (∑ l, MvPolynomial.C (c j l) * MvPolynomial.X l)) ∈
      IsLocalRing.maximalIdeal _ := fun hu => by
    rw [isUnit_gs_iff _ _ _ (mem_top' _), hzx] at hu
    exact (basicOpen_eq_of_affine (R := P) _).le hu
      (hle (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)))
  have hb : ∀ b, gs p₁ z _ ((f.appLE ⊤ (H.U k) le_top).hom b) = gs p₂ z ⊤ (e (MvPolynomial.C b)) :=
    fun b => by
      rw [gs_const _ _ _ _ hk, ← hg, pullback.condition]
      exact (gs_pull p₂ g z ⊤ trivial b).symm
  have key : gs p₁ z _ ((s j).f k) = ∑ l, gs p₂ z ⊤ (e (MvPolynomial.C (c j l))) *
      (gs p₁ z _ ((t l).f k) - gs p₂ z ⊤ (e (MvPolynomial.X l)) * gs p₁ z _ (t₀.f k)) +
      gs p₂ z ⊤ (e (∑ l, MvPolynomial.C (c j l) * MvPolynomial.X l)) * gs p₁ z _ (t₀.f k) := by
    rw [hc, gs_sum' _ _ _ hk, map_sum, gs_sum' _ _ _ (mem_top' _), Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [gs_mul _ _ _ hk, hb, map_mul, gs_mul _ _ _ (mem_top' _)]
    ring
  rw [key] at u
  exact (Ideal.add_mem _ (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (nu l))
    (Ideal.mul_mem_right _ _ nl)) u
end GlobalTheory.AmpleSpan
