-- Prove2me | solution 1 for GlobalTheory.ArcPoint.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:30:03.718232+00:00
-- url     : https://prove2.me/submissions/c6a1f9f2-1bbf-46de-bf0a-a062718f5498

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_e2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFieldOfValues
import Definitions.hex_69.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionValuesNormsIntegralPositive
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePointsStatement
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcSeriesIntegralAlgebraicOverPowerSeriesStatement
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsObjectWithThetaPointOfDegenerationSeriesStatement
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsAllPrimePowerLevelsOfSingleObjectStatement
import Definitions.hex_94.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesAlgebraicClosureCompatibleStatement
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionPolarizedCMObjectExtendsAlgClosedStatement
import Definitions.hex_0a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionObjectExistsUniqueModuliPointStatement
import Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsExtendValuation
import Theorems.hex_cf.hex_18.Thm_GlobalTheory_ArcPoint_exists_extend
import Theorems.hex_10.hex_8c.Thm_GlobalTheory_ArcPoint_exists_extend_valuation
import Theorems.hex_9f.hex_e3.Thm_GlobalTheory_ArcPoint_exists_finite_factor
import Theorems.hex_01.hex_64.Thm_GlobalTheory_ArcPoint_exists_normal_order
import Theorems.hex_5c.hex_17.Thm_GlobalTheory_ArcPoint_exists_prime_unit
import Theorems.hex_06.hex_f5.Thm_GlobalTheory_ArcPoint_intFam_map
import Theorems.hex_66.hex_a1.Thm_GlobalTheory_ArcPoint_mem_of_pow_mem
import Theorems.hex_65.hex_2b.Thm_GlobalTheory_ArcPoint_realises_of_has
import Theorems.hex_a3.hex_24.Thm_GlobalTheory_T_exists_arcSeries_integral_algebraic_over_powerSeries
import Theorems.hex_41.hex_f8.Thm_GlobalTheory_T_exists_object_with_thetaPoint_of_degenerationSeries
import Theorems.hex_94.hex_c9.Thm_GlobalTheory_T_fullTorsionObject_existsUnique_moduliPoint
import Theorems.hex_b1.hex_fd.Thm_GlobalTheory_T_fullTorsionPolarizedCMObject_extends_algClosed
import Theorems.hex_b8.hex_af.Thm_GlobalTheory_T_power_series_algebraic_closure_compatible
import Theorems.hex_b9.hex_9a.Thm_GlobalTheory_T_thetaPoints_allPrimePowerLevels_of_single_object
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.Ex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
attribute [local instance] Mdl.ring Mdl.dom Mdl.loc Mdl.alg
end GlobalTheory.Ex
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.ArcPoint
theorem solution : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∃ (R₁ : Type) (_ : CommRing R₁) (_ : IsDomain R₁) (g : PowerSeries O' →+* R₁) (y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c), Function.Injective g ∧ g.Finite ∧ IsIntegrallyClosed R₁ ∧ y₁ ≫ Y.j ≫ Y.s = jK R₁ ≫ spMap g ≫ spMap (PowerSeries.C (R := O')) ≫ spMap b ∧ RealAt Y a g y₁ ∧ ThetaInt Y g y₁ := by
  intro hV h6 hU hH hT hE hA E _ _ _ H D l Xo c W₀ Y O' _ _ _ b ϖ a hb
  have hloc : IsLocalRing O' ∧ IsPrincipalIdealRing O' := by
    rcases hb with h | h
    · letI := h.1.toField
      exact ⟨inferInstance, inferInstance⟩
    · haveI := h.1
      exact ⟨inferInstance, inferInstance⟩
  haveI := hloc.1
  haveI := hloc.2
  haveI : CharZero (PowerSeries O') := charZero_of_injective_ringHom (PowerSeries.C_injective (R := O'))
  let K₀ := FractionRing (PowerSeries O')
  let K := AlgebraicClosure K₀
  haveI : FaithfulSMul (PowerSeries O') K := (faithfulSMul_iff_algebraMap_injective _ _).2 fun x y h =>
    IsFractionRing.injective (PowerSeries O') K₀ ((algebraMap K₀ K).injective h)
  haveI : Algebra.IsAlgebraic (PowerSeries O') K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := K₀)).2 inferInstance
  have hC : Function.Injective ((algebraMap (PowerSeries O') K).comp (PowerSeries.C (R := O'))) :=
    fun x y h => PowerSeries.C_injective (FaithfulSMul.algebraMap_injective (PowerSeries O') K h)
  letI : Algebra (FractionRing O') K := (IsFractionRing.lift hC).toAlgebra
  have hK : ∀ x, algebraMap (FractionRing O') K (algebraMap O' _ x) = algebraMap (PowerSeries O') K (PowerSeries.C x) :=
    fun x => IsFractionRing.lift_algebraMap hC x
  obtain ⟨S⟩ := GlobalTheory.T.exists_arcSeries_integral_algebraic_over_powerSeries hV h6 hU hH hT hE hA E H D l Xo c W₀ Y O' b ϖ a hb K hK
  obtain ⟨n, hn, hodd, hu, hd⟩ := exists_prime_unit O' H.d_prime.ne_zero
  obtain ⟨o₀, hρ₀, h₀⟩ := GlobalTheory.T.thetaPoints_allPrimePowerLevels_of_single_object hV h6 hU hH hT hE hA E H D l Xo c W₀ Y O' b ϖ a hb K hK S n hn hodd fun j hj =>
    GlobalTheory.T.exists_object_with_thetaPoint_of_degenerationSeries hV h6 hU hH hT hE hA E H D l Xo c W₀ Y O' b ϖ a hb K hK S n j hn hodd hu hd hj
  obtain ⟨o, ho⟩ := GlobalTheory.T.power_series_algebraic_closure_compatible hV h6 hU hH hT hE hA E H D l Xo c W₀ Y O' b ϖ a hb K hK S n hn hodd hu o₀ hρ₀ h₀
  haveI := c.fin
  obtain ⟨bF, hbF⟩ := exists_extend_valuation (c.V W₀)
    ((algebraMap (PowerSeries O') K₀).comp ((PowerSeries.C (R := O')).comp b))
  have hbK : ∀ x : c.V W₀, (algebraMap K₀ K).comp bF x = algebraMap (FractionRing O') K (algebraMap O' _ (b x)) :=
    fun x => by rw [hK, RingHom.comp_apply, hbF]; rfl
  obtain ⟨hpt, -, hext⟩ := GlobalTheory.T.fullTorsionObject_existsUnique_moduliPoint hV h6 hU hH hT hE hA E H D l Xo c W₀ Y K ((algebraMap K₀ K).comp bF)
  obtain ⟨y, ⟨hy, hfull⟩, -⟩ := hpt o (fun r hr => by
      have hm : r ∈ c.V W₀ := mem_of_pow_mem _ two_ne_zero (by
        have : r ^ 2 = -(H.d : c.F) := Subtype.ext (by simpa [hr] using H.sqrt_neg_disc_sq)
        rw [this]
        exact neg_mem (natCast_mem _ _))
      exact ho.1.trans ((S.A.ρ_eq ⟨r, hm⟩ hr).trans (hbK ⟨r, hm⟩).symm))
    (fun z hz => by
      have hm : z ∈ c.V W₀ := mem_of_pow_mem _ l.A_pos.ne' (by
        have : z ^ l.A = 1 := Subtype.ext (by
          simpa [hz, zeta] using (Complex.isPrimitiveRoot_exp l.A l.A_pos.ne').pow_eq_one)
        rw [this]
        exact one_mem _)
      rw [ho.2.1 _ l.A_pos]
      exact (S.A.ζ_eq ⟨z, hm⟩ hz).trans (hbK ⟨z, hm⟩).symm)
  haveI := Xo.smooth
  haveI : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim _
  obtain ⟨L, hLf, y', hy', hy's⟩ := exists_finite_factor (pullback.snd Xo.s _) bF y hy
  obtain ⟨R₁, _, _, g, e, hgi, hgf, hRn, he⟩ := exists_normal_order (PowerSeries O') L
  have hover : (spMap (e : L →+* FractionRing R₁) ≫ y') ≫ Y.j ≫ Y.s =
      jK R₁ ≫ spMap g ≫ spMap (PowerSeries.C (R := O')) ≫ spMap b := by
    have e₁ : Y.j ≫ Y.s = pullback.snd _ _ ≫ spMap (c.V W₀).subtype := by
      rw [Model.j, Category.assoc, pullback.condition, ← Category.assoc, Y.jQ_over]
    rw [e₁, Category.assoc, ← Category.assoc y', hy's, ← spMap_comp', ← spMap_comp', ← spMap_comp', ← spMap_comp']
    refine Eq.trans (congrArg spMap (RingHom.ext fun x => ?_)) (spMap_comp' _ (algebraMap R₁ _))
    exact (congrArg (fun t => e (algebraMap K₀ L t)) (hbF x)).trans (he _)
  have hx : ∀ (C : Type) [Field C] [IsAlgClosed C] (gam : FractionRing R₁ →+* C), ∃ f : K →+* C,
      spMap f ≫ y = spMap gam ≫ spMap (e : L →+* FractionRing R₁) ≫ y' ∧
      ∀ x, f (algebraMap (PowerSeries O') K x) = gam (algebraMap R₁ _ (g x)) := by
    intro C _ _ gam
    obtain ⟨f, hf⟩ := exists_extend (K := K) (gam.comp (e : L →+* FractionRing R₁))
    refine ⟨f, ?_, fun x => ?_⟩
    · rw [← hy', ← Category.assoc, ← Category.assoc, ← spMap_comp', ← spMap_comp']
      exact congrArg (fun t => spMap t ≫ y') (RingHom.ext hf)
    · rw [← he]
      exact hf (algebraMap K₀ L (algebraMap _ K₀ x))
  refine ⟨R₁, inferInstance, inferInstance, g, _, hgi, hgf, hRn, hover, ⟨⟨hgi, hgf, hover⟩, ?_⟩, ?_⟩
  · intro C _ _ _ _ _ gam u h₁ h₂ h₃ h₄
    obtain ⟨f, hf, hf'⟩ := hx C gam
    obtain ⟨A, r, o', p₁, p₂, p₃, p₄⟩ := realises_of_has hV h6 hU hH hT hE hA E H D l Xo c W₀ Y O' b ϖ a hb K _ S o ho C f u
      (fun x => (h₁ x).trans (hf' _).symm) (fun x => by rw [hf']; exact h₂ _) (h₃.trans (hf' _).symm) h₄
    exact ⟨A, r, o', p₁, p₂, hf ▸ hext C f y o o' hfull p₃, p₄⟩
  · obtain ⟨f, hf, hf'⟩ := hx (AlgebraicClosure (FractionRing R₁)) (algebraMap _ _)
    obtain ⟨o', p₁, p₂, -⟩ := GlobalTheory.T.fullTorsionPolarizedCMObject_extends_algClosed hV h6 hU hH hT hE hA E H D K _ f o
    exact ⟨o', hf ▸ hext _ f y o o' hfull p₁, fun n j hn ho' hu hj =>
      ⟨_, p₂ _ _ (ho.2.2 _ ho'.pow).1, intFam_map (S.int n j hn ho' hu hj) g _ f hf'⟩⟩
