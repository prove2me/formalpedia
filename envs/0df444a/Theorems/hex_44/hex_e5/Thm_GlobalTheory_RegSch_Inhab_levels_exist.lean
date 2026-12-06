-- Prove2me | Theorems.hex_44.hex_e5.Thm_GlobalTheory_RegSch_Inhab_levels_exist
-- name    : GlobalTheory.RegSch.Inhab.levels_exist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:20:37.75284+00:00
-- url     : https://prove2.me/theorems/44e5bc1b-b83f-560a-b3cb-36d7b16f7940
-- title:
--   Inhab: levels exist
-- statement:
--   The Inhab construction uses the levels exist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L311-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L311-L315

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.RegSch.Inhab.levels_exist (D : D7) :
    (∀ V : HSp D, ∃ l : Lvl V, l.Good) ∧
    (∀ (T T' : HSp D) (t : ℕ) (d : HypDec T T' t) (l' : Lvl T'), l'.Good → ∃ l : Lvl T, l.Good ∧ Compat d l l') ∧
    ∀ (V : HSp D) (l : Lvl V), (l.Good ↔ GlobalTheory.EisCont.IsLevel V l.L l.c) ∧ l.K = GlobalTheory.EisCont.lev V l.L l.c := by sorry
