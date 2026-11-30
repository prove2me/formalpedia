-- Prove2me | Theorems.hex_00.hex_d9.Thm_GlobalTheory_LoopC_PerpDisc_span_inf
-- name    : GlobalTheory.LoopC.PerpDisc.span_inf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:49:33.453711+00:00
-- url     : https://prove2.me/theorems/00d93c58-aa48-52fb-87eb-6d462a3f1888
-- title:
--   Perp Disc: span inf
-- statement:
--   The Perp Disc construction uses the span inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpendicularRankIdealBound.lean#L145-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpendicularRankIdealBound.lean#L145-L153

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_fb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanInfEq
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBound
import Theorems.hex_2c.hex_47.Thm_Formalism_LFunctionChainParameters_LLcv_span_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.PerpDisc
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K] {V : Type} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [StarRing K] [FiniteDimensional K V]

theorem GlobalTheory.LoopC.PerpDisc.span_inf (L : Submodule (𝓞 K) V) (hL : Submodule.IsLattice K L) (T : Submodule K V) :
    Submodule.span K ((L ⊓ T.restrictScalars (𝓞 K) : Submodule (𝓞 K) V) : Set V) = T := by sorry
