-- Prove2me | Theorems.hex_37.hex_57.Thm_P2M_UpperTheory_Cb_Kun_Gr__d_52a682d9e261
-- name    : P2M_UpperTheory_Cb_Kun_Gr__d_52a682d9e261
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:49.68728+00:00
-- url     : https://prove2.me/theorems/3757243d-46c5-5e51-8b4f-788a28ebdff1
-- title:
--   P2 M Upper Theory Cb Kun Gr  d 52a682d9e261: P2 M Upper Theory Cb Kun Gr  d 52a682d9e261
-- statement:
--   The P2 M Upper Theory Cb Kun Gr  d 52a682d9e261 construction uses the P2 M Upper Theory Cb Kun Gr  d 52a682d9e261 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean#L63-L66

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
open UpperTheory.Cb.Kun.Gr
variable (G : Gr k V)

theorem P2M_UpperTheory_Cb_Kun_Gr__d_52a682d9e261 (a : V) : G.σ (G.d a) = - G.d (G.σ a) := by sorry

alias «UpperTheory».«Cb».«Kun».«Gr».«σd» := P2M_UpperTheory_Cb_Kun_Gr__d_52a682d9e261
