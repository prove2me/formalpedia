-- Prove2me | Theorems.hex_00.hex_87.Thm_GlobalTheory_RegSch_Inhab_good_iff_isLevel
-- name    : GlobalTheory.RegSch.Inhab.good_iff_isLevel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:15:27.169737+00:00
-- url     : https://prove2.me/theorems/008721a1-8775-568f-ab57-fc9388b94101
-- title:
--   Inhab: good iff is Level
-- statement:
--   The Inhab construction uses the good iff is Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L306-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L306-L307

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}

theorem GlobalTheory.RegSch.Inhab.good_iff_isLevel {V : HSp D} (l : Lvl V) : l.Good ↔ GlobalTheory.EisCont.IsLevel V l.L l.c := by sorry
