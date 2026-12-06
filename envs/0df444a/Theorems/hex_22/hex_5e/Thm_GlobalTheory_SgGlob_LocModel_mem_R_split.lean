-- Prove2me | Theorems.hex_22.hex_5e.Thm_GlobalTheory_SgGlob_LocModel_mem_R_split
-- name    : GlobalTheory.SgGlob.LocModel.mem_R_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:51:45.956821+00:00
-- url     : https://prove2.me/theorems/225e256e-a63a-52c0-a61a-2464d3bd7784
-- title:
--   Loc Model: mem R split
-- statement:
--   The Loc Model construction uses the mem R split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L441-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L441-L458

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing B] [Algebra K B] [TopologicalSpace B] [IsModuleTopology K B]
omit [IsNonarchimedeanLocalField K] [IsModuleTopology K B]

theorem GlobalTheory.SgGlob.LocModel.mem_R_split [MeasurableSpace B] (L : LocE K B) (G : SplitG L) (μ : Measure B) (x : B) :
    x ∈ (Model.mk L (some G) μ).R ↔ (G.e x).1 ∈ 𝒪[K] ∧ ((G.e x).1 - (G.e x).2) / (G.q : K) ∈ 𝒪[K] := by sorry
