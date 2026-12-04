-- Prove2me | solution 1 for GlobalTheory.VarietyModelRecord.models_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:00.629661+00:00
-- url     : https://prove2.me/submissions/6387d07b-3585-4da8-9343-f8c52176379a

import Mathlib
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalShimX
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VarietyWithModels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism.L2.Geo.PadPkg (md)
open GlobalTheory GlobalTheory.VarietyModelRecord
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
namespace GlobalTheory.VarietyModelRecord
theorem _root_.solution (F : ShimFam D G Lev) (w : Dat D Lev) (h : w.Indef)
    (A : VarietyWithModels D F.jC) (e : A = ofDatum F w h) (p : ℕ) [Fact p.Prime] :
    (∀ la, A.Mp p la = (F.U w).pad.Mp p la) ∧
    (∀ la, HEq (A.model p la) (md (F.U w).pad p la)) ∧
    (∀ la, HEq (A.CurveM p la) ((F.U w).pad.CurveM p la)) ∧
    (∀ la, HEq (A.degM p la) ((F.U w).pad.degM p la)) ∧
    (∀ la, HEq (A.htMdl p la) ((F.U w).pad.htMdl p la)) ∧
    ∀ (c : A.shv.CurveHT p) (c' : (F.U w).pad.CurveHT p), HEq c c' →
      (A.htCurve p c).1 = c'.1 ∧ HEq (A.htCurve p c).2 c'.2 := by
  subst e
  refine ⟨fun _ => rfl, fun _ => HEq.rfl, fun _ => HEq.rfl, fun _ => HEq.rfl, fun _ => HEq.rfl, ?_⟩
  intro c c' hc
  obtain rfl : c = c' := eq_of_heq hc
  exact ⟨rfl, HEq.rfl⟩
end GlobalTheory.VarietyModelRecord
