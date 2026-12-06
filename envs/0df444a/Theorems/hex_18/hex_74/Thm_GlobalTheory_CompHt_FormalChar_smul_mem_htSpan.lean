-- Prove2me | Theorems.hex_18.hex_74.Thm_GlobalTheory_CompHt_FormalChar_smul_mem_htSpan
-- name    : GlobalTheory.CompHt.FormalChar.smul_mem_htSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:43.669379+00:00
-- url     : https://prove2.me/theorems/1874266c-84de-56eb-9c8d-0efd8b114637
-- title:
--   Formal Char: smul mem ht Span
-- statement:
--   The Formal Char construction uses the smul mem ht Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateInclusionRaynaudExtensionAlgebraicPoint.lean#L436-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateInclusionRaynaudExtensionAlgebraicPoint.lean#L436-L490

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharAtOfMultiplicativeSeries
import Definitions.hex_50.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorsOfHodgeTateChartBou
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_51.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharacters
import Definitions.hex_70.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AddOfPtPt
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.FormalChar
open GlobalTheory.KernelNoTorsion GlobalTheory.TorsionCharacter GlobalTheory.TangentPow GlobalTheory.GmPoints
open GlobalTheory.HTLat.OmegaRank GlobalTheory.ChartBaseChange GlobalTheory.SeriesValue GlobalTheory.HodgeTateImage
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS FGLaw)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (IsCh dl)
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable [IsAlgClosed C] [CharZero C] {V : Type} [CommRing V] [IsLocalRing V] [Algebra V O]
  {G : Over (Sp V)} [GrpObj G] {π : P.G.left ⟶ G.left} (hπ : IsGrpPullback P.G G (spMap (algebraMap V O)) π)
  {d : ℕ} {x : JetSer.Fam G (Fin d)} (hx : Chart.IsUnivChart G d x) (L : FGLaw V d) (hL : JetSer.IsLawOf x L.F)
include hπ hx hL

theorem GlobalTheory.CompHt.FormalChar.smul_mem_htSpan {N : ℕ} {u : Fin N → PS O 1 d} (hu : ∀ k, IsCh (L.mapF (algebraMap V O)) (u k)) {c : O}
    (hc : ∀ f : Fin d → O, c • f ∈ Submodule.span O (Set.range fun k => dl (u k))) :
    ∀ f ∈ omega P.Gt, c • f ∈ htSpan P.Gt p := by sorry
