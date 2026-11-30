-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.jetPair_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:56:23.841794+00:00
-- url     : https://prove2.me/submissions/e0d3fef4-9890-40b1-90f4-665f5eedfa55

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_72.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleSectionDifferenceGenerator
import Theorems.hex_ec.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Coc_gm_chartGen
import Theorems.hex_fa.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Coc_chartGen_isGen
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Coc_jet_pt
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc
namespace GlobalTheory.CompanionTheory.Ar.Coc
theorem _root_.solution : ∀ (X : Scheme.{0}) (L : LB X), L.IsLB → ∀ (k : Type) [Field k] (p : ℕ) (f f' : Sp (Jet k Unit p) ⟶ X), spMap ((jetAug : Jet k Unit p →ₐ[k] k) : Jet k Unit p →+* k) ≫ f = spMap ((jetAug : Jet k Unit p →ₐ[k] k) : Jet k Unit p →+* k) ≫ f' → ∃ τ : LB.Gen (LB.LinComb L (K := Fin 2) ![f, f'] ![1, -1]), τ.IsGen ∧ ∀ (Z' : Scheme.{0}) (r : Z' ⟶ Sp k) (z : Z') (J : (Z' ⟶ X) → L.ι), Good L z J → val τ (r ≫ spMap ((jetAug : Jet k Unit p →ₐ[k] k) : Jet k Unit p →+* k)) z J = 1 := by
  intro X L hL k _ p f f' e
  obtain ⟨s₀⟩ : Nonempty (Sp k) := inferInstance
  set w₀ : Sp (Jet k Unit p) := (spMap ((jetAug : Jet k Unit p →ₐ[k] k) : Jet k Unit p →+* k)) s₀ with hw
  have hq : ∀ q : Sp (Jet k Unit p), q = w₀ := fun q => (jet_pt p q s₀).symm
  have e₀ : f' w₀ = f w₀ := by
    have := congrArg (fun m => m s₀) e
    simpa using this.symm
  obtain ⟨b, hb₀⟩ := exists_chart hL (f w₀)
  have hb : ∀ y, f y ∈ L.U b := fun y => by rw [hq y]; exact hb₀
  have hb' : ∀ y, f' y ∈ L.U b := fun y => by rw [hq y, e₀]; exact hb₀
  refine ⟨chartGen L f f' b hb hb', chartGen_isGen L hL f f' b hb hb', ?_⟩
  intro Z' r z J hJ
  set ρ := r ≫ spMap ((jetAug : Jet k Unit p →ₐ[k] k) : Jet k Unit p →+* k) with hρ
  have eρ : ρ ≫ f = ρ ≫ f' := by rw [hρ, Category.assoc, Category.assoc, e]
  have hz := hJ.mem ![f, f'] ρ
  rw [val]
  refine (gm_chartGen L f f' b hb hb' _ ρ z hz).trans ?_
  have key : ∀ ψ ψ' : Z' ⟶ X, ψ = ψ' → gm ψ z (L.U (J ψ) ⊓ L.U b) (L.g (J ψ) b) =
      gm ψ' z (L.U (J ψ') ⊓ L.U b) (L.g (J ψ') b) := by
    rintro _ _ rfl
    rfl
  exact mul_inv_eq_one.2 (key _ _ eρ)
end GlobalTheory.CompanionTheory.Ar.Coc
