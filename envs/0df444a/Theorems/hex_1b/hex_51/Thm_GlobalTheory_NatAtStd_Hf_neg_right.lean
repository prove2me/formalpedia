-- Prove2me | Theorems.hex_1b.hex_51.Thm_GlobalTheory_NatAtStd_Hf_neg_right
-- name    : GlobalTheory.NatAtStd.Hf_neg_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:07:24.608807+00:00
-- url     : https://prove2.me/theorems/1b51b467-9efe-5c57-a04f-962358c348fd
-- title:
--   Nat At Std: Hf neg right
-- statement:
--   The Nat At Std construction uses the Hf neg right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedFamilyStandardLatticesEqBaseVector.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedFamilyStandardLatticesEqBaseVector.lean#L88-L89

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_70.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyStandardLatticesEqBaseVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.NatAtStd
variable (D : D7) (T : TaylorLogMetric.Tor D) {N N' : ℕ}

theorem GlobalTheory.NatAtStd.Hf_neg_right (z x : TaylorLogMetric.VC D N N') : TaylorLogMetric.Hf D T z (-x) = -TaylorLogMetric.Hf D T z x := by sorry
