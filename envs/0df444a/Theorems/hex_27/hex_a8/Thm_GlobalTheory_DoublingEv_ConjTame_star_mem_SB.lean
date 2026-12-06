-- Prove2me | Theorems.hex_27.hex_a8.Thm_GlobalTheory_DoublingEv_ConjTame_star_mem_SB
-- name    : GlobalTheory.DoublingEv.ConjTame.star_mem_SB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:38:59.401395+00:00
-- url     : https://prove2.me/theorems/27a822ac-f065-5714-89dc-181096c92cf0
-- title:
--   Conj Tame: star mem SB
-- statement:
--   The Conj Tame construction uses the star mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameConjMap.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameConjMap.lean#L31-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_ac.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameConjMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DoublingEv
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.DoublingEv GlobalTheory.DoublingEv.ConjTame

theorem GlobalTheory.DoublingEv.ConjTame.star_mem_SB {X : Type} [TopologicalSpace X] {g : X → ℂ} (hg : g ∈ SB X) : star g ∈ SB X := by sorry
