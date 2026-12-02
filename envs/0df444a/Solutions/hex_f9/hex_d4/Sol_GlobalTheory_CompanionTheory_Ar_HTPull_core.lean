-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HTPull.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:28:40.437628+00:00
-- url     : https://prove2.me/submissions/817d1c0c-fc0f-4745-b459-8914dc9e22e3

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_a9.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateLatticeLeOmegaStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompatStatement
import Definitions.hex_9e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBaseChangeGroupStatement
import Definitions.hex_96.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChangeStatement
import Definitions.hex_63.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsHodgeTateFunctionalStatement
import Definitions.hex_c5.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalUniqueStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_7a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueEquivStatement
import Definitions.hex_65.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QuasiFiniteGroupFiniteStatement
import Definitions.hex_30.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongOrderDividesStatement
import Definitions.hex_3b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongBaseChangeStatement
import Definitions.hex_02.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongGroupPullbackStatement
import Definitions.hex_b2.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongUniqueUpToIsoStatement
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OmegaLatticeDominantCompat
import Theorems.hex_4c.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_HTPull_lieBC
import Theorems.hex_a2.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_HTPull_isHT_move
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_98.hex_dc.Thm_GlobalTheory_T_exists_base_change_group
import Theorems.hex_bb.hex_c7.Thm_GlobalTheory_T_hodge_tate_functional_base_change
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_T_torsion_along_base_change
import Theorems.hex_03.hex_2b.Thm_GlobalTheory_T_torsion_along_group_pullback
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTPull
namespace GlobalTheory.CompanionTheory.Ar.HTPull
theorem _root_.solution {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] [Algebra R R']
    (hs : Function.Injective (algebraMap R R')) {X X' : Scheme.{0}} (x : Sp R ⟶ X) (x' : Sp R' ⟶ X') (f : X' ⟶ X)
    (hx : x' ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ x)
    {G : Over X} {G' : Over X'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] (φ : G'.left ⟶ G.left)
    (hφ : IsGrpPullback G' G f φ) (hsm : Smooth G.hom) {T : Type} [CommGroup T] [Finite T] (Γ : BT.QFGroup R T)
    (N : ℕ) (i : Γ.G.left ⟶ G.left) (hi : Γ.IsTorsionAlong G x N i)
    {L L' : Type} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R' L']
    (M₀ : LieModel G x L) (M₀' : LieModel G' x' L') :
    ∃ (Γ' : BT.QFGroup R' T) (i' : Γ'.G.left ⟶ G'.left) (β : L →+ L'), Γ'.IsTorsionAlong G' x' N i' ∧
      (∀ e, (M₀'.pt (β e)).left ≫ φ = Spec.map (CommRingCat.ofHom (dualMap (algebraMap R R'))) ≫ (M₀.pt e).left) ∧
      Submodule.span R' (Set.range β) = ⊤ ∧
      (∀ l : Module.Dual R L, ∃ l' : Module.Dual R' L', ∀ e, l' (β e) = algebraMap R R' (l e)) ∧
      ∀ (χ : T →* Rˣ) (w₀ : Module.Dual R L) (w₀' : Module.Dual R' L'), (∀ e, w₀' (β e) = algebraMap R R' (w₀ e)) →
        Γ.IsHT i M₀ N χ w₀ → Γ'.IsHT i' M₀' N ((Units.map (algebraMap R R' : R →* R')).comp χ) w₀' := by
  obtain ⟨Γ', F, hF⟩ := GlobalTheory.T.exists_base_change_group R T Γ R' (algebraMap R R') hs
  have tor₁ := GlobalTheory.T.torsion_along_base_change R T Γ X G x N i hi R' (algebraMap R R') Γ' F hF
  obtain ⟨i', hi', tor'⟩ := GlobalTheory.T.torsion_along_group_pullback R' T Γ' X X' G G' f φ x' _ N (F ≫ i) hφ hx tor₁
  have key : ∀ y : Sp R' ⟶ X, x' ≫ f = y → ∃ M₂ : LieModel G y L', ∀ e, (M₀'.pt e).left ≫ φ = (M₂.pt e).left := by
    rintro _ rfl
    exact ⟨LieMove.pushModel hφ M₀', fun _ => rfl⟩
  obtain ⟨M₂, hM₂⟩ := key _ hx
  obtain ⟨β, hβ, -, hsp, hext⟩ := lieBC (algebraMap R R') x _ rfl hsm M₀ M₂
  refine ⟨Γ', i', β, tor', fun e => ?_, hsp, hext, fun χ w₀ w₀' hw H => ?_⟩
  · rw [hM₂, hβ]
  · have H' := GlobalTheory.T.hodge_tate_functional_base_change R T Γ X G x N i hi L M₀ R' Γ' F hF tor₁ L' M₂ β hβ hsp χ w₀ w₀' hw H
    exact isHT_move Γ' hφ.1 hi' tor'.isOver hM₂ H'
end GlobalTheory.CompanionTheory.Ar.HTPull
