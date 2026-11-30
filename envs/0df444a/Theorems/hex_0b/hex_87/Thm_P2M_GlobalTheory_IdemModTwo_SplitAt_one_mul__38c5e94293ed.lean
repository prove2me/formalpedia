-- Prove2me | Theorems.hex_0b.hex_87.Thm_P2M_GlobalTheory_IdemModTwo_SplitAt_one_mul__38c5e94293ed
-- name    : P2M_GlobalTheory_IdemModTwo_SplitAt_one_mul__38c5e94293ed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:54:53.675979+00:00
-- url     : https://prove2.me/theorems/0b878fb6-3b79-5a4b-a0a2-2e970c7145ad
-- title:
--   P2 M Global Theory Idem Mod Two Split At one mul  38c5e94293ed: P2 M Global Theory Idem Mod Two Split At one mul  38c5e94293ed
-- statement:
--   The P2 M Global Theory Idem Mod Two Split At one mul  38c5e94293ed construction uses the P2 M Global Theory Idem Mod Two Split At one mul  38c5e94293ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsSplitIdempotentsOfRelTraceOneModTwo.lean#L262-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsSplitIdempotentsOfRelTraceOneModTwo.lean#L262-L263

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}

theorem P2M_GlobalTheory_IdemModTwo_SplitAt_one_mul__38c5e94293ed {v} {e : Formalism.L2.Theta.AE D} (he : SplitAt D v e) : fj D 1 * e = e := by sorry

alias «GlobalTheory».«IdemModTwo».«SplitAt».«one_mul'» := P2M_GlobalTheory_IdemModTwo_SplitAt_one_mul__38c5e94293ed
