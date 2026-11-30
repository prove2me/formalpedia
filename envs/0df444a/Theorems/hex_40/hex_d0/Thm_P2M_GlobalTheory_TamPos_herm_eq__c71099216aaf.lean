-- Prove2me | Theorems.hex_40.hex_d0.Thm_P2M_GlobalTheory_TamPos_herm_eq__c71099216aaf
-- name    : P2M_GlobalTheory_TamPos_herm_eq__c71099216aaf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:14:29.234335+00:00
-- url     : https://prove2.me/theorems/40d0f568-a39e-569b-9d12-cc1f6b34a683
-- title:
--   P2 M Global Theory Tam Pos herm eq  c71099216aaf: P2 M Global Theory Tam Pos herm eq  c71099216aaf
-- statement:
--   The P2 M Global Theory Tam Pos herm eq  c71099216aaf construction uses the P2 M Global Theory Tam Pos herm eq  c71099216aaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeIntegralIndex.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeIntegralIndex.lean#L14-L16

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.TamPos
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_GlobalTheory_TamPos_herm_eq__c71099216aaf (G : Matrix (Fin r) (Fin r) E) (x y : Fin r → E) :
    herm G x y = x ⬝ᵥ (G *ᵥ fun b => cc (y b)) := by sorry

alias «GlobalTheory».«TamPos».«herm_eq'» := P2M_GlobalTheory_TamPos_herm_eq__c71099216aaf
