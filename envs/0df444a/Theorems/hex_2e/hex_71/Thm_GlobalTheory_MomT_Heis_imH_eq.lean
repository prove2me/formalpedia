-- Prove2me | Theorems.hex_2e.hex_71.Thm_GlobalTheory_MomT_Heis_imH_eq
-- name    : GlobalTheory.MomT.Heis.imH_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:01:16.48382+00:00
-- url     : https://prove2.me/theorems/2e719b36-748d-57a8-a96f-3e3970e5506e
-- title:
--   Heis: im H eq
-- statement:
--   The Heis construction uses the im H eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeylHeisenbergOperatorCalculusRational.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeylHeisenbergOperatorCalculusRational.lean#L55-L59

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_0d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.Heis
variable {X : Fields} (A : Amb X) {a b : ℕ}

theorem GlobalTheory.MomT.Heis.imH_eq (x y : HomE X.E a b) : imH A x y = coc A x y - coc A y x := by sorry
