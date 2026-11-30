-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth.isLieEigen_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:27:03.029566+00:00
-- url     : https://prove2.me/submissions/008bc40f-1b28-4ffe-a24e-af25a219f04b

import Mathlib
import Definitions.hex_65.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSubFibreSubFib
import Definitions.hex_ae.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitNatCastStalk
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_70.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConstStalk
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_93.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtEigen
import Definitions.hex_39.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrthogonalMetricHermitianBundle
import Theorems.hex_60.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_FlagFib_valAt_eigen
import Theorems.hex_ae.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_isTanAt
import Theorems.hex_79.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_base
import Theorems.hex_49.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_left_eq_iff
import Theorems.hex_66.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_spec_dual_eps
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagFib GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth
open GroundTheory.Heights₂.Heights LieTangent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K]
  {J : K → Type} {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth
theorem _root_.solution (𝔐 : HodgeCpt Y S y) {L : Type} [Field L] [NumberField L] (z : Sp (𝓞 L) ⟶ 𝔐.X)
    (hp : genPt 𝔐.ξ ⤳ centre (spMap (algebraMap (𝓞 L) L) ≫ z))
    (g₀ : c.F →+* 𝔐.X.presheaf.stalk (centre (spMap (algebraMap (𝓞 L) L) ≫ z)))
    (hg : (genMap 𝔐.ξ ⟨_, hp⟩).comp g₀ = 𝔐.cst) (s : CMType H ⊕ CMType H) (U : Submodule Ω 𝔐.Li) (hU : U ≤ 𝔐.Vgen s)
    (σ : L →+* ℂ) {V : Type} [AddCommGroup V] [Module (𝓞 L) V] (MB : LieModel 𝔐.t.G z V) (x : V)
    (hx : x ∈ subGens 𝔐.M U z MB)
    (w : epsAt (spMap (σ.comp (algebraMap (𝓞 L) L)) ≫ z) ⟶ 𝔐.t.G)
    (hw : MB.Lifts (σ.comp (algebraMap (𝓞 L) L)) (𝟙 𝔐.t.G.left) x w) :
    IsLieEigen 𝔐.t.act (spMap (σ.comp (algebraMap (𝓞 L) L)) ≫ z)
      ((σ.comp ((Scheme.stalkClosedPointTo (spMap (algebraMap (𝓞 L) L) ≫ z)).hom.comp g₀)).comp (labelEmb c s)) w := by
  obtain ⟨e, he, v, hval, hl⟩ := hx
  have hσ : spMap σ ≫ spMap (algebraMap (𝓞 L) L) ≫ z = spMap (σ.comp (algebraMap (𝓞 L) L)) ≫ z := by
    rw [← Category.assoc]
    exact congrArg (· ≫ z) (spec_comp _ _)
  have hd : dualMap (σ.comp (algebraMap (𝓞 L) L)) = (dualMap σ).comp (dualMap (algebraMap (𝓞 L) L)) := by
    refine RingHom.ext fun a => ?_
    ext <;> simp
  have hw' : w = epsBase σ hσ ≫ v := by
    refine (left_eq_iff σ hσ w v).1 ?_
    have h1 : w.left = spMap (dualMap (σ.comp (algebraMap (𝓞 L) L))) ≫ (MB.pt x).left := by
      simpa [LieModel.Lifts] using hw
    have h2 : v.left = spMap (dualMap (algebraMap (𝓞 L) L)) ≫ (MB.pt x).left := by
      simpa [LieModel.Lifts] using hl
    rw [h1, h2, hd, ← Category.assoc]
    exact congrArg (· ≫ (MB.pt x).left) (spec_comp _ _).symm
  subst hw'
  refine ⟨isTanAt_base σ hσ hval.isTanAt, fun a => ?_⟩
  have ev := GlobalTheory.CompanionTheory.Ar.FlagFib.valAt_eigen E H D l Xo c Y S Ω K J y 𝔐 L _ hp g₀ hg s e v a (hU he) hval
  have e1 : ((epsBase σ hσ ≫ v) ≫ 𝔐.t.act.act a).left =
      Spec.map (CommRingCat.ofHom (dualMap σ)) ≫ (v ≫ 𝔐.t.act.act a).left := rfl
  rw [e1, ev, ← Category.assoc, spec_dual_eps, Category.assoc]
  rfl
end GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth
