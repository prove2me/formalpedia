-- Prove2me | Theorems.hex_2a.hex_aa.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MultiplicationKernelIdentity_ev_lin
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity.ev_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:38:18.81632+00:00
-- url     : https://prove2.me/theorems/2aaae603-6e52-4b8a-8705-a8f22e1fd1cf
-- title:
--   Multiplication Kernel Identity: ev lin
-- statement:
--   The Multiplication Kernel Identity construction uses the ev lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/MultiplicationKernelIdentity.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/MultiplicationKernelIdentity.lean#L63-L64

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
variable {C : Type} [Field C]
variable {O : Type} [CommRing O] {S : Type} [Fintype S] [DecidableEq S]

theorem GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity.ev_lin (a : S → O) (s t : S) : ev a s (lin a t) = a s - a t := by sorry
