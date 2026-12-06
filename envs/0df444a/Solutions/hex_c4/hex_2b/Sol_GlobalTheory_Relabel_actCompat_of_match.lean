-- Prove2me | solution 1 for GlobalTheory.Relabel.actCompat_of_match
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:39:42.23959+00:00
-- url     : https://prove2.me/submissions/01517371-1707-475a-a45e-0d3b358bba10

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteIsAlgClosedCExtStatement
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePointsStatement
import Definitions.hex_52.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionCoordinatesEqDegenerationSeriesStatement
import Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsEqDegenerationSeriesStatement
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionPolarizedCMObjectExtendsAlgClosedStatement
import Definitions.hex_67.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LiftValuationIntegralNormStatement
import Definitions.hex_fb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValuesStatement
import Definitions.hex_52.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespondStatement
import Definitions.hex_18.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValuesStatement
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesOfExpansionLawsStatement
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegraStatement
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionActionInValuesStatement
import Definitions.hex_46.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionIsometryTwistByRootsOfDataIsoStatement
import Definitions.hex_09.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullTorsionIsometryOfTateIsoQStatement
import Definitions.hex_74.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisedRosatiGeneratorValuesMoveAlongIsoStatement
import Definitions.hex_0c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoValuesConstantOfSameCubeThetaStatement
import Definitions.hex_e1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoRespectsEndomorphismOfTorsionCompatStatement
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionLabelsActionCompatStatement
import Definitions.hex_dc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionQuotientActionCompatOfRosatiValuesStatement
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsCoordsRelabelledTwistedDataSeriesStatement
import Definitions.hex_e2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescendedTorsionIsometryThetaCoordinatesStatement
import Definitions.hex_55.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVROverPowerSeriesUniformiserStatement
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisedModelValuedExtensionStatement
import Definitions.hex_66.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionIsoOfLinearUniformisationTripleStatement
import Definitions.hex_63.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsNormPull
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesAlgebraicClosureCompatible
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_6b.hex_f4.Thm_GlobalTheory_T_abelianPartValues_of_expansionLaws
import Theorems.hex_de.hex_e8.Thm_GlobalTheory_T_abelianPartValues_torsion_pairing_separation_integral
import Theorems.hex_2c.hex_5d.Thm_GlobalTheory_T_arcTorsionLabels_action_compat
import Theorems.hex_99.hex_75.Thm_GlobalTheory_T_lineBundleIso_values_constant_of_same_cube_theta
import Theorems.hex_6c.hex_ce.Thm_GlobalTheory_T_normalisedRosatiGenerator_values_move_along_iso
import Theorems.hex_21.hex_84.Thm_GlobalTheory_T_torsionQuotientAction_compat_of_rosatiValues
import Theorems.hex_b3.hex_0e.Thm_GlobalTheory_T_torusExtension_action_in_values
import Theorems.hex_cc.hex_34.Thm_GlobalTheory_T_torus_torsion_points_correspond_values
import Theorems.hex_e3.hex_ad.Thm_GlobalTheory_T_valuesIso_respects_endomorphism_of_torsion_compat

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
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
open GlobalTheory GlobalTheory.Relabel
theorem solution (hL : Laws) (hL2 : Laws2) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {D : Datum H} {l : Geo.Tor.Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O']
    [IsDomain O'] [IsLocalRing O'] [IsNoetherianRing O'] {b : O →+* O'} (a : ArcIn D l β O' b)
    {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C] [Algebra (FractionRing O') C]
    (hO : CExt O' ⊥ C) (A : Lift a C) {u : Cˣ} {r : ℕ → Cˣ} {o : Full D C} (M : Mdl o) (hTI : M.P.TorsionIso)
    {f : O' →+* M.W} {u₀ : M.W}
    (hint : A.ν.IntN) (hr : Roots u r) {n : ℕ} (hn : n.Prime) (ho : Odd n) (h1 : ‖(n : C)‖ = 1)
    {N' : NumD C} (ν' : NumOf M.P.D.toPre C N') (J : NumD.Iso (A.N.twist A.be u) N')
    (hX : ∀ (x : 𝓞 E) y, ν'.eX (J.e (A.arc.act x y)) = x • ν'.eX (J.e y))
    (hlab : ∀ j x (p : (A.N.twist A.be u).QT (n ^ j)) (q' : N'.QT (n ^ j)) p' z,
      TwRel A.be u (r (n ^ j)) (A.q _ x) p → q'.1.1.toAdd = J.e p.1.1.toAdd → J.Rel p.1.2 q'.1.2 → ν'.QPt p' q' →
      z.left = (o.I.ev (n ^ j) x).left ≫ M.φ → M.P.ToA C (n ^ j) p' z)
    {DW : DegPre M.W} [Module (𝓞 E) DW.X] (oW : letI := H.starRing; DW.OAct (𝓞 E)) (φ : _) (he : _) (w : _) (e : _)
    (νW : NumOf DW C (A.N.twist A.be u)) (hm : GlobalTheory.LN.Match a f u₀ DW oW φ he w e)
    (hA : ∀ x, (νW.eA x).left ≫ φ = (A.ν.eA x).left) (hg : GeoIso νW ν' J.toIso) :
    letI := H.starRing
    ActCompat A.ν a.oa ν' M.P.oD A.be u r J := by
  letI := H.starRing
  have hG := hL.globalFns
  have hnC : (n : C) ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
  obtain ⟨hp, hw, -, hact, -⟩ := hm
  have hT := GlobalTheory.T.abelianPartValues_torsion_pairing_separation_integral hL hL2 (GlobalTheory.T.abelianPartValues_of_expansionLaws hL) O' a.D₀ a.even a.bimult C hO A.N A.ν hint n hn ho h1
  have eW : ∀ x (y : A.N.A), actV (N := A.N.twist A.be u) νW oW.onB x y = actV A.ν a.oa.onB x y := fun x y => by
    refine νW.eA.injective (Over.OverMorphism.ext (hp.1.hom_ext ?_ (by rw [Over.w, Over.w])))
    refine Eq.trans ?_ (hA _).symm
    have a₁ : νW.eA (actV (N := A.N.twist A.be u) νW oW.onB x y) = _ := νW.eA.apply_symm_apply _
    have a₂ : A.ν.eA (actV A.ν a.oa.onB x y) = _ := A.ν.eA.apply_symm_apply _
    refine (congrArg (fun q => q.left ≫ φ) a₁).trans (Eq.trans ?_ (congrArg (fun q => q.left) a₂).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hact x)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (hA y))))
  have hB : ∀ x (y : A.N.A), J.φ (actV (N := A.N) A.ν a.oa.onB x y) = actV ν' M.P.oD.onB x (J.φ y) := fun x y => by
    rw [← eW]
    refine GlobalTheory.T.valuesIso_respects_endomorphism_of_torsion_compat hL _ _ _ C _ _ νW ν' J.toIso hg _ oW.onB M.P.oD.onB n hn hnC x (fun j y hy => ?_) y
    refine (congrArg J.φ (eW x y)).trans ?_
    exact GlobalTheory.T.arcTorsionLabels_action_compat hL GlobalTheory.T.torus_torsion_points_correspond_values E H D O' C A.arc o M hTI N' ν' _ A.be u (r (n ^ j)) J (n ^ j) (pow_pos hn.pos j)
      (hr.pow (pow_pos hn.pos j)) (hlab j) x y hy
  refine GlobalTheory.T.torsionQuotientAction_compat_of_rosatiValues hG GlobalTheory.T.torus_torsion_points_correspond_values E H D O' M.W C A.arc M.P.D.toPre M.P.oD M.P.D.psi_even M.P.D.tau_bimult N' ν' _ A.be u r J hr
    (fun x y z => ?_) hX hB fun x => ?_
  · refine (A.be_eq _ _).trans (Eq.trans ?_ (A.be_eq _ _).symm)
    simp only [ArcF.act]
    erw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact a.be_adj _ _ _
  obtain ⟨ρ, hρ⟩ := (GlobalTheory.T.torusExtension_action_in_values hG _ _ C _ A.ν (𝓞 E)).1 a.oa.onB x
  obtain ⟨ρW, hρW⟩ := (GlobalTheory.T.torusExtension_action_in_values hG _ _ C _ νW (𝓞 E)).1 oW.onB x
  obtain ⟨ρ', hρ'⟩ := (GlobalTheory.T.torusExtension_action_in_values hG _ _ C _ ν' (𝓞 E)).1 M.P.oD.onB x
  refine ⟨ρ, ρ', hρ, hρ', fun (y y' : A.N.A) => ?_⟩
  obtain ⟨w', κ, hw', hκ⟩ := GlobalTheory.T.lineBundleIso_values_constant_of_same_cube_theta hL _ _ f DW a.D₀ C A.N _ A.be u νW A.ν φ w hp hw hA n hT.div (fun t => by
    obtain ⟨s, h₁, h₂⟩ := hT.good t
    exact ⟨s, h₁, fun h => by rw [h, norm_zero] at h₂; exact zero_ne_one h₂⟩)
  have hTF : (TF (R := M.W) C).hom ≫ spMap f = (TF (R := O') C).hom := by
    have := congrArg (· ≫ a.D₀.P.A.hom) (hA 1)
    rwa [Category.assoc, hp.1.w, ← Category.assoc, Over.w, Over.w] at this
  have e₁ := GlobalTheory.T.normalisedRosatiGenerator_values_move_along_iso hL _ _ DW a.D₀ C _ A.N νW A.ν (𝓞 E) oW.onB a.oa.onB _ w' (MonoidHom.id A.N.A) (fun _ => κ) hw'
    (by rw [Category.assoc, hp.1.w, ← hTF, ← Category.assoc, ← Category.assoc, Over.w, Over.w])
    (fun y => by rw [← Category.assoc, ← Over.comp_left, lift_snd]; exact hA y) (fun y => (hκ y).symm) eW x ρW ρ hρW hρ y y'
  have e₂ : ρ y y' = ρW y y' := mul_right_cancel₀ (by simp) e₁
  obtain ⟨Φ, w₂, wv, g₁, g₂, g₃, g₄, g₅⟩ := hg
  have e₃ := GlobalTheory.T.normalisedRosatiGenerator_values_move_along_iso hL _ _ DW M.P.D.toPre C _ N' νW ν' (𝓞 E) oW.onB M.P.oD.onB _ w₂ J.φ.toMonoidHom wv g₂
    (by rw [Over.w, Over.w]) (fun y => by rw [← Over.comp_left, ← Category.assoc, g₃, lift_snd]; rfl) g₄
    (fun x y => (congrArg J.φ (eW x y)).trans (hB x y)) x ρW ρ' hρW hρ' y y'
  have h0 : wv 1 ≠ 0 := by
    have hU : ⊤ ≤ (lift (𝟙 (TF (R := M.W) C)) (νW.eA 1)).left ⁻¹ᵁ (LB.div _ _).U
        (fun _ => ν'.J (ν'.eA (J.φ 1)).left, fun _ => νW.J (νW.eA 1).left) := fun p _ => by
      refine (⟨Set.mem_iInter.2 fun _ => ?_, Set.mem_iInter.2 fun _ => ?_⟩ : _ ∈ (LB.div
        (M.P.D.toPre.P.L.pull (Φ.hom ≫ snd (TF (R := M.W) C) M.P.D.toPre.P.A).left)
        (DW.P.L.pull (snd (TF (R := M.W) C) DW.P.A).left)).U _)
      · have := ν'.good (ν'.eA (J.φ 1)).left (Set.mem_univ p)
        have e : (lift (𝟙 (TF (R := M.W) C)) (νW.eA 1)).left ≫ (Φ.hom ≫ snd _ _).left = (ν'.eA (J.φ 1)).left := by
          rw [← Over.comp_left, ← Category.assoc, g₃, lift_snd]
        exact (congrArg (fun t => t p ∈ M.P.D.toPre.P.L.U (ν'.J (ν'.eA (J.φ 1)).left)) e).mpr this
      · have := νW.good (νW.eA 1).left (Set.mem_univ p)
        have e : (lift (𝟙 (TF (R := M.W) C)) (νW.eA 1)).left ≫ (snd (TF (R := M.W) C) DW.P.A).left = (νW.eA 1).left := by
          rw [← Over.comp_left, lift_snd]
        exact (congrArg (fun t => t p ∈ DW.P.L.U (νW.J (νW.eA 1).left)) e).mpr this
    rw [g₄, valF, dif_pos hU]
    exact (((Units.isUnit _).map _).map _).ne_zero
  have key : ∀ (s t : A.N.A) (p q : C), p * (wv s * wv y' * wv (y * t)) = q * (wv (s * y') * wv y * wv t) →
      p * (J.h s * J.h y' * J.h (y * t) : Cˣ) = q * (J.h (s * y') * J.h y * J.h t : Cˣ) := fun s t p q h => by
    refine mul_right_cancel₀ (pow_ne_zero 3 h0) ?_
    have b₁ := g₅ s
    have b₂ := g₅ y'
    have b₃ := g₅ (y * t)
    have b₄ := g₅ (s * y')
    have b₅ := g₅ y
    have b₆ := g₅ t
    have alg : ∀ p q a₁ a₂ a₃ c₁ c₂ c₃ a₁' a₂' a₃' c₁' c₂' c₃' t : C, a₁ * t = a₁' → a₂ * t = a₂' → a₃ * t = a₃' →
        c₁ * t = c₁' → c₂ * t = c₂' → c₃ * t = c₃' → p * (a₁' * a₂' * a₃') = q * (c₁' * c₂' * c₃') →
        p * (a₁ * a₂ * a₃) * t ^ 3 = q * (c₁ * c₂ * c₃) * t ^ 3 := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl h
      linear_combination h
    exact alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b₁ b₂ b₃ b₄ b₅ b₆ h
  have e₄ := key _ _ _ _ e₃
  rw [← e₂] at e₄
  erw [eW (star x) y, eW x y'] at e₄
  exact e₄
