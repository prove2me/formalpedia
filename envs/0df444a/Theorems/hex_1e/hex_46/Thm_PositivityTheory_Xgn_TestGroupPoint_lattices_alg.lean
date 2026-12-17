-- Prove2me | Theorems.hex_1e.hex_46.Thm_PositivityTheory_Xgn_TestGroupPoint_lattices_alg
-- name    : PositivityTheory.Xgn.TestGroupPoint.lattices_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:08:42.190689+00:00
-- url     : https://prove2.me/theorems/1e467c18-ee2f-59d5-b696-93c939b991f0
-- title:
--   Test Group Point: lattices alg
-- statement:
--   The Test Group Point construction uses the lattices alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsDualFamily.lean#L40-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsDualFamily.lean#L40-L161

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_1e.hex_a7.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceFamilyPairing
import Definitions.hex_15.hex_9e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceLocalizationExists
import Definitions.hex_8d.hex_98.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsCmTypeEmbedding
import Definitions.hex_af.hex_10.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceDifferentialsExist
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_d9.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsDualFamily
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint

theorem PositivityTheory.Xgn.TestGroupPoint.lattices_alg {O Ω C : Type} [CommRing O] [Field Ω] [Field C] [Algebra O Ω] [Algebra O C] [Algebra Ω C]
    (R : Subalgebra O Ω) (RC : Subalgebra O C) (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC)
    {L Li : Type} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Projective R L]
    [AddCommGroup Li] [Module Ω Li] (toLi : L →ₗ[R] Li) (hbc : IsBaseChange Ω toLi)
    (j : Module.Dual R L →ₗ[R] Module.Dual Ω Li) (hj : ∀ u v, j u (toLi v) = algebraMap R Ω (u v))
    (om : Submodule R (Module.Dual Ω Li)) (hom : om = LinearMap.range j) {g : ℕ}
    (io : om →ₛₗ[toRC R RC hR] (Fin g → RC)) (ev : Li → ((Fin g → C) →ₗ[C] C))
    (hio : Submodule.span RC (Set.range io) = ⊤)
    (hev : ∀ v (u : om), ev v (fun k => (io u k : C)) = algebraMap Ω C (u.1 v))
    {r : ℕ} (b : Fin r → Li) (co : Li →ₗ[Ω] (Fin r → Ω)) (hco : ∀ k, co (b k) = Pi.single k 1)
    (W : AddSubgroup (Fin r → Ω)) (hW1 : ∀ v, co (toLi v) ∈ W)
    (hW2 : ∀ a ∈ W, ∀ u ∈ om, u (∑ k, a k • b k) ∈ R) :
    (∀ z : Fin r → C, z ∈ spanOver RC (bcMap Ω C _ '' dotDual R W) ↔
        ∃ u : Fin g → RC, ∀ k, z k = ev (b k) fun j => (u j : C)) ∧
    ∀ a : Fin r → C, a ∈ spanOver RC (bcMap Ω C _ '' W) ↔
      ∀ u : Fin g → RC, ∑ k, a k * ev (b k) (fun j => (u j : C)) ∈ RC := by sorry
