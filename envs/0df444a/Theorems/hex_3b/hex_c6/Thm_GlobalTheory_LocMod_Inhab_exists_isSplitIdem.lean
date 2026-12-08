-- Prove2me | Theorems.hex_3b.hex_c6.Thm_GlobalTheory_LocMod_Inhab_exists_isSplitIdem
-- name    : GlobalTheory.LocMod.Inhab.exists_isSplitIdem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:56:38.388552+00:00
-- url     : https://prove2.me/theorems/3bc6acd2-eb50-5141-86b2-3434b968e4bf
-- title:
--   Inhab: exists is Split Idem
-- statement:
--   The Inhab construction uses the exists is Split Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlaceOverTwo.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlaceOverTwo.lean#L34-L38

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_fb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPlaceOverTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
noncomputable section
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.Inhab

theorem GlobalTheory.LocMod.Inhab.exists_isSplitIdem : ∀ D : D7, ∃ e : Formalism.L2.Theta.AE D, IsSplitIdem D e := by sorry
