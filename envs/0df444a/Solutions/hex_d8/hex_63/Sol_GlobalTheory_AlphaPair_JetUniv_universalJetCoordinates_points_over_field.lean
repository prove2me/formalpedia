-- Prove2me | solution 1 for GlobalTheory.AlphaPair.JetUniv.universalJetCoordinates_points_over_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:15:38.834002+00:00
-- url     : https://prove2.me/submissions/dafbb94c-0fe4-483f-9402-23ce2c7ae985

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_ae.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UniversalChartPointsOverFieldPoint
import Theorems.hex_9c.hex_ef.Thm_GlobalTheory_AlphaPair_JetUniv_lft_w
import Theorems.hex_fb.hex_87.Thm_GlobalTheory_AlphaPair_JetUniv_lft_inj
import Theorems.hex_0c.hex_5e.Thm_GlobalTheory_AlphaPair_JetUniv_unitSec_w
import Theorems.hex_ea.hex_b0.Thm_GlobalTheory_AlphaPair_JetUniv_eq_one_iff
import Theorems.hex_8b.hex_06.Thm_GlobalTheory_AlphaPair_JetUniv_aug_X
import Theorems.hex_1e.hex_e2.Thm_GlobalTheory_AlphaPair_JetUniv_univ_left
import Theorems.hex_23.hex_24.Thm_GlobalTheory_AlphaPair_JetUniv_aug_left
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_AlphaPair_JetUniv_hom_eq
import Theorems.hex_d6.hex_f9.Thm_GlobalTheory_AlphaPair_JetUniv_exists_jetHom
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
import Theorems.hex_bf.hex_c4.Thm_GlobalTheory_ChartBaseChange_exists_pt_of_aug
import Theorems.hex_dd.hex_14.Thm_GlobalTheory_ChartBaseChange_fib_cond
import Theorems.hex_2f.hex_01.Thm_GlobalTheory_ChartBaseChange_fib_ker
import Theorems.hex_0f.hex_f0.Thm_GlobalTheory_ChartBaseChange_pt_eps_self
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.JetUniv
open GlobalTheory.ChartBaseChange (fib fibLift fibFst fibSnd fib_cond fib_ker exists_pt_of_aug pt_eps_self)
variable {V : Type} [CommRing V] {G : Over (Sp V)} [GrpObj G] {κ : Type}
variable {Ω : Type} [Field Ω] [Algebra V Ω] {A : Type} [CommRing A] [Algebra Ω A] [Algebra V A] [IsScalarTower V Ω A]
namespace GlobalTheory.AlphaPair.JetUniv
theorem _root_.solution [IsLocalRing V] {d : ℕ} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ G}
    (hx : GlobalTheory.PowGerm.IsUnivJ G (Fin 1 × Fin d) x) {P : PtFam (spMap (algebraMap V Ω)) G d}
    (hP : IsJetPt (algebraMap V Ω) x P) (π : A →ₐ[Ω] Ω) (hπ : IsNilpotent (RingHom.ker π)) :
    (∀ a : Fin d → A, (∀ j, IsNilpotent (a j)) → P A a = 1 → a = 0) ∧
    ∀ z : overAt (spMap (algebraMap V Ω)) A ⟶ G, homAt _ π ≫ z = 1 →
      ∃ a : Fin d → A, (∀ j, IsNilpotent (a j)) ∧ P A a = z := by
  have hq : Function.Surjective (π.restrictScalars V) := fun r => ⟨algebraMap Ω A r, π.commutes r⟩
  obtain ⟨m, hm⟩ := hπ
  have hJ : RingHom.ker (π.restrictScalars V) ^ (m + 1) = ⊥ := by
    show RingHom.ker π ^ (m + 1) = ⊥
    rw [pow_succ, hm, zero_mul]
    rfl
  have hP' : ∀ ψ : Jet V (Fin 1 × Fin d) m →ₐ[V] A,
      lft (P A fun j => ψ (Ideal.Quotient.mk _ (MvPolynomial.X ((0 : Fin 1), j)))) =
        spMap (ψ : Jet V (Fin 1 × Fin d) m →+* A) ≫ lft (x m) := fun ψ =>
    hP A m (ψ : Jet V (Fin 1 × Fin d) m →+* A) fun v =>
      (ψ.commutes v).trans (IsScalarTower.algebraMap_apply V Ω A v)
  refine ⟨fun a ha h1 => ?_, fun z hz => ?_⟩
  · have ha0 : ∀ j, π.restrictScalars V (a j) = 0 := fun j => ((ha j).map (π.restrictScalars V)).eq_zero
    obtain ⟨ψ, hψ⟩ := exists_jetHom (V := V) hJ (fun p : Fin 1 × Fin d => a p.2) fun p => ha0 p.2
    have hl := hP' ψ
    rw [show (fun j => ψ (Ideal.Quotient.mk _ (MvPolynomial.X ((0 : Fin 1), j)))) = a from funext fun j => hψ _,
      (eq_one_iff _).1 h1, hom_eq] at hl
    have e := (univ_left hx _ hq hJ (spMap (algebraMap V A) ≫ unitSec G)
      (by rw [Category.assoc, unitSec_w, Category.comp_id])
      (by rw [← Category.assoc, spMap_comp_alg])).unique (y₁ := ψ)
      (y₂ := (Algebra.ofId V A).comp jetAug) ⟨fun i => by rw [hψ, ha0], hl⟩
      ⟨fun i => by rw [AlgHom.comp_apply, aug_X, map_zero, map_zero], aug_left hx A m⟩
    funext j
    have h3 := hψ (0, j)
    rw [e, AlgHom.comp_apply, aug_X, map_zero] at h3
    exact h3.symm
  · obtain ⟨ψ, ⟨h0, h1⟩, -⟩ := univ_left hx _ hq hJ (lft z) ((lft_w z).trans hom_eq) (by
      have h3 : spMap (π : A →+* Ω) ≫ lft z = _ := (eq_one_iff _).1 hz
      rw [hom_eq (A := Ω)] at h3
      exact h3)
    refine ⟨fun j => ψ (Ideal.Quotient.mk _ (MvPolynomial.X (0, j))), fun j => ⟨m + 1, ?_⟩,
      lft_inj ((hP' ψ).trans h1.symm)⟩
    have := Ideal.pow_mem_pow (RingHom.mem_ker.2 (h0 (0, j))) (m + 1)
    rwa [hJ, Ideal.mem_bot] at this
end GlobalTheory.AlphaPair.JetUniv
