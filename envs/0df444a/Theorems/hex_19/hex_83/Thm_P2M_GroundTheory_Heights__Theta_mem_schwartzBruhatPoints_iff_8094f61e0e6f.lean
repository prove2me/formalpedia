-- Prove2me | Theorems.hex_19.hex_83.Thm_P2M_GroundTheory_Heights__Theta_mem_schwartzBruhatPoints_iff_8094f61e0e6f
-- name    : P2M_GroundTheory_Heights__Theta_mem_schwartzBruhatPoints_iff_8094f61e0e6f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:34:37.116509+00:00
-- url     : https://prove2.me/theorems/1983b949-1b45-5963-914c-39a259ac4d66
-- title:
--   P2 M Ground Theory Heights  Theta mem schwartz Bruhat Points iff 8094f61e0e6f: P2 M Ground Theory Heights  Theta mem schwartz Bruhat Points iff 8094f61e0e6f
-- statement:
--   The P2 M Ground Theory Heights  Theta mem schwartz Bruhat Points iff 8094f61e0e6f construction uses the P2 M Ground Theory Heights  Theta mem schwartz Bruhat Points iff 8094f61e0e6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourier.lean#L101-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourier.lean#L101-L119

import Mathlib
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Measure Matrix Module TensorProduct
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical nonZeroDivisors
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K]
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Theta_mem_schwartzBruhatPoints_iff_8094f61e0e6f (b : Basis ι K X) {f : AdelicPoints K X → ℂ} :
    f ∈ schwartzBruhatPoints K X ↔ f ∘ (adelicCoord b).symm ∈ schwartzBruhatPi K ι := by sorry

alias «GroundTheory».«Heights₂».«Theta».«mem_schwartzBruhatPoints_iff» := P2M_GroundTheory_Heights__Theta_mem_schwartzBruhatPoints_iff_8094f61e0e6f
