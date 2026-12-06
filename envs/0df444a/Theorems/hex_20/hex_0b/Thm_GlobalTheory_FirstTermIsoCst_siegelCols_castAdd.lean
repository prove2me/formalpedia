-- Prove2me | Theorems.hex_20.hex_0b.Thm_GlobalTheory_FirstTermIsoCst_siegelCols_castAdd
-- name    : GlobalTheory.FirstTermIsoCst.siegelCols_castAdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:06:09.179593+00:00
-- url     : https://prove2.me/theorems/200ba60a-2711-5c7d-9a9f-91944d7e9d7e
-- title:
--   First Term Iso Cst: siegel Cols cast Add
-- statement:
--   The First Term Iso Cst construction uses the siegel Cols cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentSiegelCols.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentSiegelCols.lean#L21-L22

import Mathlib
import Definitions.hex_2f.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnisoClauseOfFirstTerm
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_01.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentSiegelCols
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FirstTermIsoCst
variable (D : D7) {n : ℕ}

theorem GlobalTheory.FirstTermIsoCst.siegelCols_castAdd (i j : Fin n) : siegelCols D n (Fin.castAdd n i) j = if i = j then 1 else 0 := by sorry
