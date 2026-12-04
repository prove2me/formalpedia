-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HTTie.core_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:37:10.181679+00:00
-- url     : https://prove2.me/submissions/a68097d3-af19-4a5a-aaf6-5c0de81c0501

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_e5.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCharacterSectionStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_d6.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStalkFractionOfGenericStatement
import Definitions.hex_75.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionFieldStatement
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Definitions.hex_39.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NatCastSmulMemHtLat
import Theorems.hex_23.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_valAt_one
import Theorems.hex_8c.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_exists_data
import Theorems.hex_ef.hex_4c.Thm_GlobalTheory_T_existsUnique_tangent_dual_number
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_68.hex_cd.Thm_PositivityTheory_HtPt_Htat_QuotientDualMap_valAt_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G]
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
variable [IsCommMonObj G] {R : Type} [CommRing R] [IsLocalRing R] {x : Spec (CommRingCat.of R) ⟶ X} {g : R →+* Ω}
  (hg : Function.Injective g) (hkx : Spec.map (CommRingCat.ofHom g) ≫ x = ξ) (M : LieModel G ξ E)
  {L : LB G.left} {N : ℕ} {e : (Over.mk ξ ⟶ G) → (Over.mk ξ ⟶ G) → Ωˣ} (hw : GenWeil G L ξ N e) {q : X}
include hkx hg
namespace GlobalTheory.CompanionTheory.Ar.HTTie
theorem _root_.solution [IsDomain R] {T : Type} [CommGroup T] [Finite T] (Γ' : QFGroup R T) (i : Γ'.G.left ⟶ G.left)
    (htor : Γ'.IsTorsionAlong G x N i) {w : Module.Dual Ω E}
    (hom : ∀ e' (v : epsAt x ⟶ G), IsTanAt G x v → (M.pt e').left = Spec.map (CommRingCat.ofHom (dualMap g)) ≫ v.left →
      ∃ r, g r = w e') :
    M.IsHTFormOver N x g ((N : Ω) • w) := by
  obtain ⟨L₀, _, _, M₀, j, w₀, hjl, hwj⟩ := exists_data hkx M hom hg
  refine ⟨inferInstance, T, inferInstance, Γ', i, L₀, inferInstance, inferInstance, M₀, j, 1, (N : R) • w₀, htor, hjl,
    ⟨1, fun t => ?_, fun l => ?_⟩, fun l => ?_⟩
  · refine (valAt_one (Y := Γ'.G.left) (Γ'.pt t).left ⊤ le_top).trans ?_
    simp
  · obtain ⟨v', ⟨hv1, hv2⟩, -⟩ := GlobalTheory.T.existsUnique_tangent_dual_number R T Γ' X G x N i htor L₀ M₀ l
    refine ⟨v', hv1, hv2, (valAt_one v' ⊤ le_top).trans ?_⟩
    have hN : Ideal.Quotient.mk (Ideal.span {(N : R)}) (((N : R) • w₀) l) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (by
        simpa using Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (N : R)))
    rw [hN]
    simp
  · simp [hwj]
end GlobalTheory.CompanionTheory.Ar.HTTie
