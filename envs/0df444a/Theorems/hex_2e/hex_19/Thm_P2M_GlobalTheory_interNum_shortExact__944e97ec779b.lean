-- Prove2me | Theorems.hex_2e.hex_19.Thm_P2M_GlobalTheory_interNum_shortExact__944e97ec779b
-- name    : P2M_GlobalTheory_interNum_shortExact__944e97ec779b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:25.89055+00:00
-- url     : https://prove2.me/theorems/2e19cac6-84fc-5fe7-8908-0ea81abd5336
-- title:
--   P2 M Global Theory inter Num short Exact  944e97ec779b: P2 M Global Theory inter Num short Exact  944e97ec779b
-- statement:
--   The P2 M Global Theory inter Num short Exact  944e97ec779b construction uses the P2 M Global Theory inter Num short Exact  944e97ec779b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/FiniteCohPushforwardIffOfIsClosedImmersion.lean#L799-L805
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/FiniteCohPushforwardIffOfIsClosedImmersion.lean#L799-L805

import Mathlib
import Definitions.hex_47.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SumNegOnePowFinrankEqZero
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
open GlobalTheory
open CechPic
variable {X Y Z : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
  {ι κ : Type} [Fintype ι] [Fintype κ]
variable {F G : X.Modules} {L L' : ι → LB X} {M N A B : LB X}
variable {k}
variable {S : ShortComplex X.Modules}

theorem P2M_GlobalTheory_interNum_shortExact__944e97ec779b (hS : S.ShortExact) (hL : ∀ i, (L i).IsLB)
    (h₁ : ∀ T, FiniteCoh k (twist S.X₁ (lbInvProd L T)))
    (h₃ : ∀ T, FiniteCoh k (twist S.X₃ (lbInvProd L T))) :
    interNum k S.X₂ L = interNum k S.X₁ L + interNum k S.X₃ L := by sorry

alias «GlobalTheory».«interNum_shortExact'» := P2M_GlobalTheory_interNum_shortExact__944e97ec779b
