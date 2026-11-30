-- Prove2me | Theorems.hex_08.hex_a1.Thm_GlobalTheory_AdelicLatMove_smul_mem_closure
-- name    : GlobalTheory.AdelicLatMove.smul_mem_closure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:12:58.3794+00:00
-- url     : https://prove2.me/theorems/08a1cccf-505e-58e0-87e7-ca1b412e3a4c
-- title:
--   Adelic Lat Move: smul mem closure
-- statement:
--   The Adelic Lat Move construction uses the smul mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L77-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L77-L101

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

theorem GlobalTheory.AdelicLatMove.smul_mem_closure {n : ℕ} (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (r : EAf D)
    (hr : r ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) :
    ∀ y ∈ AddSubgroup.closure (pureSet Λ), r • y ∈ AddSubgroup.closure (pureSet Λ) := by sorry
