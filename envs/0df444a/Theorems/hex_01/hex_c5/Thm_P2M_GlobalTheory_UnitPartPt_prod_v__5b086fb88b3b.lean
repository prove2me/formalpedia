-- Prove2me | Theorems.hex_01.hex_c5.Thm_P2M_GlobalTheory_UnitPartPt_prod_v__5b086fb88b3b
-- name    : P2M_GlobalTheory_UnitPartPt_prod_v__5b086fb88b3b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:52:39.579738+00:00
-- url     : https://prove2.me/theorems/01c506ef-eb0f-5ecf-be63-b9347df382d7
-- title:
--   P2 M Global Theory Unit Part Pt prod v  5b086fb88b3b: P2 M Global Theory Unit Part Pt prod v  5b086fb88b3b
-- statement:
--   The P2 M Global Theory Unit Part Pt prod v  5b086fb88b3b construction uses the P2 M Global Theory Unit Part Pt prod v  5b086fb88b3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRaynaudPointUnitPartCoordinates.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRaynaudPointUnitPartCoordinates.lean#L103-L111

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_58.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRaynaudPointUnitPartCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.UnitPartPt
variable {R : Type} [CommRing R] [IsDomain R]
variable (Q : DegPre R)

theorem P2M_GlobalTheory_UnitPartPt_prod_v__5b086fb88b3b (mu χ : Q.X) {U : Type} [CommGroup U] (f : ((𝟙_ (Over (Sp R))).left ⟶ Q.P.A.left) → U) :
    ∏ k, f (vφ Q mu χ k) ^ vε k =
      (f (Q.c χ * Q.c mu).left)⁻¹ * f (Q.c χ).left * f (Q.c mu).left * (f (1 : 𝟙_ (Over (Sp R)) ⟶ Q.P.A).left)⁻¹ := by sorry

alias «GlobalTheory».«UnitPartPt».«prod_vφ» := P2M_GlobalTheory_UnitPartPt_prod_v__5b086fb88b3b
