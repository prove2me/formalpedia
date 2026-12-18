-- Prove2me | solution 1 for GlobalTheory.Mum.galAct_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:05:01.340577+00:00
-- url     : https://prove2.me/submissions/3c74e8ca-52a7-4728-bfad-6366c0a2f328

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_f8.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyGaloisActionPulledBackUniformisationStatement
import Definitions.hex_b7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisActionOnUniformisedGroupPulledData
import Theorems.hex_5c.hex_f2.Thm_GlobalTheory_T_nonempty_galoisAction_pulledBack_uniformisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum
namespace GlobalTheory.Mum
theorem _root_.solution : ∀ (R R' : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ρ : R →+* R'), Base R → FinExt ρ → IsGal ρ → ∀ (D : DegData R (maximalIdeal R)) (D' : DegData R' (maximalIdeal R')) (hD : IsPullDeg ρ D.toPre D'.toPre) (A' : PolAV (Sp (FractionRing R'))) (G' : Over (Sp R')) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ (U' : Unif (maximalIdeal R') D' A' G'), Nonempty (GalAct ρ hD U') := by
  intro R R' _ _ _ _ _ _ ρ hB hF hG D D' hD A' G' _ _ hS U'
  exact GlobalTheory.T.nonempty_galoisAction_pulledBack_uniformisation R hB R' ρ hF hG D D' hD A' G' hS U'
end GlobalTheory.Mum
