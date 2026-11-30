-- Prove2me | Theorems.hex_2a.hex_6b.Thm_PositivityTheory_Xgn_SequenceFamilyOverlap_step
-- name    : PositivityTheory.Xgn.SequenceFamilyOverlap.step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:59:12.734011+00:00
-- url     : https://prove2.me/theorems/2a6b8a86-c0e3-5a7f-abf5-63527902c81c
-- title:
--   Sequence Family Overlap: step
-- statement:
--   The Sequence Family Overlap construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SequenceFamilyOverlap.lean#L100-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SequenceFamilyOverlap.lean#L100-L140

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_c5.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalUniqueStatement
import Definitions.hex_96.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChangeStatement
import Definitions.hex_65.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QuasiFiniteGroupFiniteStatement
import Definitions.hex_3b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongBaseChangeStatement
import Definitions.hex_ad.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongUniqueUpToIso
import Definitions.hex_85.hex_9f.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_BtExistsBc
import Definitions.hex_47.hex_fe.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SameGenericPointCharts
import Definitions.hex_02.hex_1b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceFamilyOverlap
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceFamilyOverlap

theorem PositivityTheory.Xgn.SequenceFamilyOverlap.step {R B Ω : Type} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B] [Field Ω] (φ : R →+* B)
    (hφ : Function.Injective φ) (k : R →+* Ω) (k' : B →+* Ω) (hk : ∀ r, k' (φ r) = k r)
    (a : FractionRing R →+* Ω) (a' : FractionRing B →+* Ω) (ha : ∀ r, a (algebraMap R _ r) = k r)
    (ha' : ∀ r, a' (algebraMap B _ r) = k' r)
    {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] (hsm : Smooth G.hom) (x : Sp R ⟶ X) (x' : Sp B ⟶ X)
    (hx : x' = spMap φ ≫ x) {ξ : Sp Ω ⟶ X} {T : Type} [CommGroup T] (Γ : QFGroup R T) (N : ℕ)
    (i : Γ.G.left ⟶ G.left) (hi : Γ.IsTorsionAlong G x N i)
    {L L' Li : Type} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module B L'] [AddCommGroup Li] [Module Ω Li]
    (M : LieModel G x L) (M' : LieModel G x' L') (M₀ : LieModel G ξ Li) (tl : L → Li)
    (htl : ∀ v, (M₀.pt (tl v)).left = spMap (dualMap k) ≫ (M.pt v).left) (jj : L' →+ Li)
    (hjj : ∀ v, (M₀.pt (jj v)).left = spMap (dualMap k') ≫ (M'.pt v).left)
    (hjs : ∀ (b : B) e, jj (b • e) = k' b • jj e) :
    (∀ l, tl l ∈ Set.range jj) ∧
    ∃ (Γ' : QFGroup B T) (i' : Γ'.G.left ⟶ G.left), Γ'.IsTorsionAlong G x' N i' ∧
      (∀ t, spMap a ≫ (Γ.pt t).left ≫ i = spMap a' ≫ (Γ'.pt t).left ≫ i') ∧
      ∀ (χ : T →* Rˣ) (w : Module.Dual R L) (W : Module.Dual Ω Li), (∀ l, W (tl l) = k (w l)) →
        Γ.IsHT i M N χ w → ∃ w' : Module.Dual B L', (∀ e, W (jj e) = k' (w' e)) ∧
          Γ'.IsHT i' M' N ((Units.map (φ : R →* B)).comp χ) w' := by sorry
