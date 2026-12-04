-- Prove2me | Theorems.hex_48.hex_58.Thm_GlobalTheory_CuspFamilyCompare_torsionParam_transfer
-- name    : GlobalTheory.CuspFamilyCompare.torsionParam_transfer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:30:41.773994+00:00
-- url     : https://prove2.me/theorems/48582071-79aa-5b39-9ac4-a4b9d8da2dbb
-- title:
--   Cusp Family Compare: torsion Param transfer
-- statement:
--   The Cusp Family Compare construction uses the torsion Param transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InputExistsOfMemberExists.lean#L456-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InputExistsOfMemberExists.lean#L456-L492

import Mathlib
import Definitions.hex_ff.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PairingSsNu
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MonomialNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CuspFamilyCompare

theorem GlobalTheory.CuspFamilyCompare.torsionParam_transfer : ∀ (E : Type) [Field E] [NumberField E] [StarRing (𝓞 E)] (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (𝔄 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (A₀ : Out.PolAV (Sp (𝓞 K))) (oa : A₀.OAct (𝓞 E)) (x : KeyIn K) (φ : x.P.A.left ⟶ A₀.A.left), IsGrpPullback x.P.A A₀.A (gmap K) φ → letI := GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.fracAlg σ; (∀ κ, GlobalTheory.IndefiniteRowSideFullHecke.MonomialNorms.IsTorsionParam 𝔄 oa.act x φ κ → ∃ pa, GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.IsTorsionParam σ A₀ oa 𝔄 pa ∧ ∀ a, (pa a).left = (κ a).left ≫ φ) ∧ ∀ pa, GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.IsTorsionParam σ A₀ oa 𝔄 pa → ∃ κ, GlobalTheory.IndefiniteRowSideFullHecke.MonomialNorms.IsTorsionParam 𝔄 oa.act x φ κ ∧ ∀ a, (pa a).left = (κ a).left ≫ φ := by sorry
