-- Prove2me | solution 1 for GlobalTheory.PhiTie.exists_datAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:22:10.114415+00:00
-- url     : https://prove2.me/submissions/d47fb863-41ad-4404-90d5-0b1c7db3a89f

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_97.hex_a3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GramSpace
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_6a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_DegenerationDataAtModelPointOfUniformisation
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodForm
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionIsoOfLinearUniformisationTriple
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnAbelianLocusUniformisation
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_ae.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsReducedBasisLePhiCy
import Theorems.hex_6d.hex_0b.Thm_GlobalTheory_EtaVal_datAt_of_uniformisation
import Theorems.hex_fb.hex_6a.Thm_GlobalTheory_PhiTie_logb_uniformiser
import Theorems.hex_23.hex_ce.Thm_GlobalTheory_PhiTie_unif_clauses
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
import Theorems.hex_c6.hex_fc.Thm_GlobalTheory_ValForm_hasVal_coord
import Theorems.hex_d4.hex_cb.Thm_GlobalTheory_ValForm_main
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons
open GlobalTheory GlobalTheory.PhiTie
theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {Dw : Datum H}
    {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β₀ : O →+* c.F} (Y : Model Xo c β₀)
    (la : HeightOneSpectrum (𝓞 c.F)) (hB : PointsOfFlagModel.BaseAt la β₀) (S : CDVR) (io : c.F →+* S.Fr) (e : ℕ)
    (ho : OverLa la S.V io e) (x : Sp S.Fr ⟶ Xo.X) (s : LB.Sec (PPx x)) (G : SAB H (Sp S.V))
    (I : GlobalTheory.EtaVal.IntSec Xo S.V x s G)
    (hx : x ≫ Xo.s = spMap (io.comp (IntermediateField.inclusion c.le).toRingHom))
    (C : SCF (WeightAlgebra.resCh la)) (Pc : PointsOfFlagModel.PtC Y C) (eF : S.Fr →+* ↥C.S) (h1 : eF.comp io = Pc.fK)
    (h2 : ∀ a : S.V, ‖eF (algebraMap S.V S.Fr a)‖ ≤ 1)
    (h3 : ∀ a ∈ maximalIdeal S.V, ‖eF (algebraMap S.V S.Fr a)‖ < 1)
    (h4 : Pc.y ≫ pullback.fst _ _ = spMap eF ≫ x)
    (P : PELUnif (maximalIdeal S.V) G) (ϖ : S.V) (hϖ : Irreducible ϖ)
    (Q : P.D.toPre.X → ℤ) (hQ : IsQ P.D.toPre ϖ Q) :
    ∃ (A : DatAt Y Pc) (g : A.Ylat ≃+ P.D.toPre.X),
      (∀ a b, ((Q (g a + g b) - Q (g a) - Q (g b) : ℤ) : ℝ) = (e : ℝ) * ramOverZ la * A.beta a b) ∧
      ∀ a, (Q (g a) : ℝ) = (e : ℝ) * ramOverZ la * (A.beta a a / 2) := by
  obtain ⟨⟨mI⟩, hU, htors⟩ := unif_clauses S x s G I P
  let f : S.V →+* intO ↥C.S := (eF.comp (algebraMap S.V S.Fr)).codRestrict _ h2
  obtain ⟨A, g, hg⟩ := GlobalTheory.EtaVal.datAt_of_uniformisation E H Dw l Xo c _ _ Y la hB S io e ho x s G
    I hx S (RingHom.id _) G mI P hU htors _ C Pc eF f h1 h4
    (fun _ => rfl) h3
  obtain ⟨Q', β, hQ', -, hβ, hβ2, hb⟩ := GlobalTheory.ValForm.main E H S.V G P ϖ hϖ _ fun _ => rfl
  obtain rfl : Q = Q' := funext fun χ => by
    obtain ⟨r, hr, -⟩ := (GlobalTheory.PsiCoordLocal.main S.V P.D inferInstance χ).1
    exact hasVal_unique hϖ (GlobalTheory.ValForm.hasVal_coord (hQ χ) hr) (GlobalTheory.ValForm.hasVal_coord (hQ' χ) hr)
  have hinj : Function.Injective ((intO ↥C.S).subtype.comp f) :=
    eF.injective.comp (IsFractionRing.injective S.V S.Fr)
  have hlog := logb_uniformiser la S io e ho hϖ ((intO ↥C.S).subtype.comp f) h2 C.norm_p
  have key : ∀ a b, (e : ℝ) * ramOverZ la * A.beta a b = (β : _ →ₗ[ℤ] _ →ₗ[ℤ] ℝ) (g a) (g b) := fun a b => by
    rw [hg, hb _ _ _ hinj h2, ← _root_.mul_assoc, hlog, _root_.one_mul]
  refine ⟨A, g.toAddEquiv, fun a b => ?_, fun a => ?_⟩
  · exact ((key a b).trans (hβ _ _)).symm
  · rw [← mul_div_assoc, key, hβ2]
    exact (mul_div_cancel_left₀ _ two_ne_zero).symm
