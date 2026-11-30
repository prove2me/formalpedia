-- Prove2me | Theorems.hex_21.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_absNorm_map_mapRingHom_a899c26f569c
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_absNorm_map_mapRingHom_a899c26f569c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:37:28.690739+00:00
-- url     : https://prove2.me/theorems/21c7d8da-39b8-5dbb-b5fd-4769dd064a94
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements abs Norm map map Ring Hom a899c26f569c: P2 M Ground Theory Heights  Heights Nine Statements abs Norm map map Ring Hom a899c26f569c
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements abs Norm map map Ring Hom a899c26f569c construction uses the P2 M Ground Theory Heights  Heights Nine Statements abs Norm map map Ring Hom a899c26f569c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L15-L22

import Mathlib
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
import Definitions.hex_fa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
variable {Em K : Type} [Field Em] [NumberField Em] [Field K] [NumberField K] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_absNorm_map_mapRingHom_a899c26f569c (s : Em →+* K) (b : Ideal (𝓞 Em)) :
    letI : Algebra Em K := s.toAlgebra
    Ideal.absNorm (b.map (RingOfIntegers.mapRingHom s)) = Ideal.absNorm b ^ Module.finrank Em K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«absNorm_map_mapRingHom» := P2M_GroundTheory_Heights__Heights_NineStatements_absNorm_map_mapRingHom_a899c26f569c
