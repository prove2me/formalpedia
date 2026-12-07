-- Prove2me | Theorems.hex_29.hex_fc.Thm_UpperTheory_N_conclusion_split
-- name    : UpperTheory.N.conclusion_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:13:37.659044+00:00
-- url     : https://prove2.me/theorems/29fc49b2-25ff-54e0-b7be-52133a8d9ee9
-- title:
--   N: conclusion split
-- statement:
--   The N construction uses the conclusion split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/ConclusionSplitOfHub.lean#L33-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/ConclusionSplitOfHub.lean#L33-L94

import Mathlib
import Definitions.hex_07.hex_69.Def_Development_AutomorphicArithmetic_ResidueCharacters_LiftExponentAdmissibleColsRowsOfCrystalline
import Definitions.hex_e4.hex_0b.Def_Development_AutomorphicArithmetic_ResidueCharacters_BlockConditionAtPlacesOfJumpWindow
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsLengthAdmissibleOfNonzeroJumps
import Definitions.hex_ce.hex_01.Def_Development_AutomorphicArithmetic_ResidueCharacters_AmbOfSetPt
import Definitions.hex_a9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedPlacesDeclared
import Definitions.hex_dc.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointConditionsRangeBound
import Definitions.hex_f1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgeTateJumpWindowOfJumpSetsStatement
import Definitions.hex_b5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientConditionsAtGoodStatement
import Definitions.hex_ef.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleAtGoodPointsOfCoefRingTakenAtLiveStatement
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoFiniteTrivialRepUnramifiedColumnPlacesAStatement
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointConditionsOfPointGaloisRepFamiliesStatement
import Definitions.hex_94.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAwayStatement
import Definitions.hex_cc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAboveStatement
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualAbsIrredGoodPointOfResidualIrred
import Definitions.hex_ae.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitCaseBoundAtPointOfAdmittedItemsStatement
import Definitions.hex_a8.hex_47.Def_Development_AutomorphicArithmetic_ResidueCharacters_ConclusionSplitOfHub
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a6.hex_3e.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_h0W
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N

theorem UpperTheory.N.conclusion_split (Pr : Hypotheses₂) (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (nch : NChoice D) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (X : KillingConditions.HubData D) (C₂ : ℝ) (S : Setup L nch HW X C₂)
    (i : D.nd.Loc) (hg : D.nd.l i ∉ TwistedPlaces.gset D) (N : ℕ) (hC : CycAt N i) (hL : EmbeddingTypes.hypL i)
    (hdecl : ∀ ep, (∃ dc : TruncatedSeriesCountingIdentities.Decl D i, EmbeddingTypes.hypDecl i dc ep) ∧ EmbeddingTypes.ambTypeD (D := D) i ep)
    (hK : LiftK (D.loc (D.nd.l i)) ∧ InvariantsKilledOverCyclotomic (D.loc (D.nd.l i)) ∧ TBK (D.loc (D.nd.l i))) :
    ∃ dc : TruncatedSeriesCountingIdentities.Decl D i, EmbeddingTypes.RowsAreConj i dc ∧ ∀ π ∈ D.nd.Zgood i,
      EmbeddingTypes.ShaBoundTheoremB i (X.ρ i) π dc (eL (D.nd.l i) N (Formalism.MainNotions.N.hN L))
        (fun _ => c0L (D.nd.l i) N (GlobalTheory.HubX.hOf L) (4 * D.R.n * D.R.nV))
        (cBL (D.nd.l i) N ⌊2 * L.sc.b⌋₊ (4 * D.R.n * D.R.nV) D.R.t) ∧
      (∀ u ∈ dc.col, (Br.h0W i u (X.ρ i) π : ℝ) ≤
        (D.R.r : ℝ) * (c0L (D.nd.l i) N (GlobalTheory.HubX.hOf L) (4 * D.R.n * D.R.nV) : ℕ)) ∧
      ∀ v ∈ D.nd.Q i, D.nd.zeta i v ≠ 1 := by sorry
