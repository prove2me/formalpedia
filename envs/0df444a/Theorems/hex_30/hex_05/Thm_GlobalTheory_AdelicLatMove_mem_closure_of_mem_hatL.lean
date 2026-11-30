-- Prove2me | Theorems.hex_30.hex_05.Thm_GlobalTheory_AdelicLatMove_mem_closure_of_mem_hatL
-- name    : GlobalTheory.AdelicLatMove.mem_closure_of_mem_hatL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:31:04.848164+00:00
-- url     : https://prove2.me/theorems/30056ed6-d4e1-511f-a819-3de4443a8095
-- title:
--   Adelic Lat Move: mem closure of mem hat L
-- statement:
--   The Adelic Lat Move construction uses the mem closure of mem hat L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L103-L111

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.AdelicLatMove
variable {D : D7}

theorem GlobalTheory.AdelicLatMove.mem_closure_of_mem_hatL {n : ℕ} (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (y : Fin n → EAf D)
    (hy : y ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ) : y ∈ AddSubgroup.closure (pureSet Λ) := by sorry
