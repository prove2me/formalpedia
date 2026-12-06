-- Prove2me | Theorems.hex_18.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_trans
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_trans
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:34:03.58489+00:00
-- url     : https://prove2.me/theorems/18a324ef-c191-5f4c-8212-cd412de4f33f
-- title:
--   Flat: exists trans
-- statement:
--   The Flat construction uses the exists trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeDvrDegree.lean#L72-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeDvrDegree.lean#L72-L109

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_11.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeSpanIndependentStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_b9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenSecondStatement
import Definitions.hex_6b.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseConstantsRegularStatement
import Definitions.hex_51.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharpolySplitsOfEmbeddingsStatement
import Definitions.hex_57.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeGermEigenStatement
import Definitions.hex_4c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreCurveGermPowersStatement
import Definitions.hex_26.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationBoundedFrameStatement
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeDvrDegree
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_trans {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
    {X : Scheme.{0}} {t : SAB H X} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {d r : ℕ} {M : LieModel t.G ξ (Fin d → Ω)}
    (S : GermSys t ξ M) {ρ : 𝓞 E →+* Module.End Ω (Fin d → Ω)} {𝓗 : HodgeLat M.lat ρ H.bar r} (hg : S.Gives 𝓗)
    (σ : E →+* Ω) (p q : Cpt ξ) (h : q.1 ⤳ p.1) (τ : 𝓞 E →+* X.presheaf.stalk q.1)
    (hτ : ∀ a, genMap ξ q (τ a) = σ (a : E)) {φ' ψ' : Germ.Pt (X.presheaf.stalk q.1) 1 d}
    {lam' : Germ.PS (X.presheaf.stalk q.1) 2 d}
    (he : transH (S.φ p) (S.ψ p) (S.lam p) = transH (S.φ q) (S.ψ q) (S.lam q) ∘ₗ
      transH (fun i => MvPowerSeries.map (genMap ξ q) (φ' i)) (fun i => MvPowerSeries.map (genMap ξ q) (ψ' i))
        (MvPowerSeries.map (genMap ξ q) lam'))
    {xp : Fin r → (Fin d → X.presheaf.stalk p.1) × (Fin d → X.presheaf.stalk p.1)}
    {xq : Fin r → (Fin d → X.presheaf.stalk q.1) × (Fin d → X.presheaf.stalk q.1)}
    (hxq : IsHBasis (S.g q).B xq) {u : Fin r → (Fin d → Ω) × Module.Dual Ω (Fin d → Ω)}
    (hu : LinearIndependent Ω u) {Ap Aq : Matrix (Fin r) (Fin r) Ω}
    (hAp : ∀ j, HT.eigProj 𝓗.ρH σ (toH S p (xp j)) = ∑ l, Ap j l • u l)
    (hAq : ∀ j, HT.eigProj 𝓗.ρH σ (toH S q (xq j)) = ∑ l, Aq j l • u l) :
    ∃ Mt : Matrix (Fin r) (Fin r) (X.presheaf.stalk q.1), Ap = Mt.map (genMap ξ q) * Aq ∧
      ∀ j, transH φ' ψ' lam' (vmap (X.presheaf.stalkSpecializes h).hom (xp j)) - ∑ l, Mt j l • xq l ∈
        eigW (S.g q).B τ := by sorry
