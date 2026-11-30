-- Prove2me | Theorems.hex_43.hex_74.Thm_GlobalTheory_LoopC_PerpDisc_mem_perp
-- name    : GlobalTheory.LoopC.PerpDisc.mem_perp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:49:26.528482+00:00
-- url     : https://prove2.me/theorems/43741bb2-aeb6-5672-b251-f68952fb3b47
-- title:
--   Perp Disc: mem perp
-- statement:
--   The Perp Disc construction uses the mem perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpendicularRankIdealBound.lean#L98-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpendicularRankIdealBound.lean#L98-L110

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_fb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanInfEq
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBound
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
omit [NumberField K] [FiniteDimensional K V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.LoopC.PerpDisc.mem_perp (h : V →ₗ⋆[K] V →ₗ[K] K) (P : Submodule (𝓞 K) V) (x : V) :
    x ∈ (⨅ p ∈ P, LinearMap.ker (h p) : Submodule K V) ↔
      ∀ p ∈ Submodule.span K (P : Set V), h p x = 0 := by sorry
