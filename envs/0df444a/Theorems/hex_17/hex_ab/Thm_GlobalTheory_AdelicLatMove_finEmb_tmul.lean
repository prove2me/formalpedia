-- Prove2me | Theorems.hex_17.hex_ab.Thm_GlobalTheory_AdelicLatMove_finEmb_tmul
-- name    : GlobalTheory.AdelicLatMove.finEmb_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:32:50.70605+00:00
-- url     : https://prove2.me/theorems/17abb1c7-a663-5980-8e97-a26554850f9c
-- title:
--   Adelic Lat Move: fin Emb tmul
-- statement:
--   The Adelic Lat Move construction uses the fin Emb tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L23-L24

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

theorem GlobalTheory.AdelicLatMove.finEmb_tmul (e : D.host.E) (α : Af D.host.F) :
    finEmb D (e ⊗ₜ[D.host.F] α) = (pairA D.host.F 0 α) ⊗ₜ[D.host.F] e := by sorry
