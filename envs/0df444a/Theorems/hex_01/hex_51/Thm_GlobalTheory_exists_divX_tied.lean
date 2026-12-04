-- Prove2me | Theorems.hex_01.hex_51.Thm_GlobalTheory_exists_divX_tied
-- name    : GlobalTheory.exists_divX_tied
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:39.737429+00:00
-- url     : https://prove2.me/theorems/01511539-06ce-5568-b229-88e9487f045d
-- title:
--   Global Theory: exists div X tied
-- statement:
--   The Global Theory construction uses the exists div X tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VarietyWithModels.lean#L212-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VarietyWithModels.lean#L212-L216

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
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_90.hex_0c.Thm_Formalism_L2_Geo_datW_N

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
open GlobalTheory

theorem GlobalTheory.exists_divX_tied : ∀ (D : D7) (X₀ : DivX D) (G : DV.Geo D.what₂.LL) (Lev : Type) (F : ShimFam D G Lev) (iM : ∀ j (c : (F.Uw j).Comp), (X₀.MjH j).V →ₗ[D.what₂.LL] G.Fn ((F.Uw j).alg.Yv c)), (∀ j c x, iM j c x ∈ G.H0 ((F.Uw j).alg.Yv c) ((F.Uw j).alg.Lw c (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D F.κg j) i)))) → ∃ (X : DivX D) (hG : X.geo = G) (hL : X.Lev = Lev), X.MjH = X₀.MjH ∧ X.kapR = X₀.kapR ∧ X.logLam = X₀.logLam ∧ X.Qp = X₀.Qp ∧ ∃ (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) (ng : NgPkg) (U : ∀ w : Dat D X.Lev, ShimU D X.geo jC ng w) (lp : X.Lev → Finset ℕ) (hl : ∀ κ, ∀ p ∈ lp κ, p.Prime) (κg : X.Lev) (ePl : ∀ (p : ℕ) [Fact p.Prime], X.PlP p ≃ PlL D p) (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (U (datW D κg j)).Comp), HEq U F.U ∧ HEq κg F.κg ∧ TiedX X lp hl κg ePl U eC := by sorry
