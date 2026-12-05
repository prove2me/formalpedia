-- Prove2me | solution 1 for GlobalTheory.T.diamond_action_on_hermitianChartClasses
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:39:40.647046+00:00
-- url     : https://prove2.me/submissions/9187b653-aee5-45c1-82ab-ca2da0f53dce

import Mathlib
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondActionOnHermitianChartClasses
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_45.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondActionOnHermitianChartClassesStatement
import Theorems.hex_04.hex_01.Thm_GlobalTheory_Mem_Col2_diamond_action_on_classes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
theorem solution : ∀ {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n} {ST : Finset (HeightOneSpectrum (𝓞 E))} (A : TDat S ST) (T : ℕ), S.Ok → A.Ok T → (∀ P c, S.cl c.1 (A.diaPt P 1 c) = c) ∧ (∀ P a b c, S.cl c.1 (A.diaPt P (a * b) c) = S.cl c.1 (A.diaPt P a (S.cl c.1 (A.diaPt P b c)))) ∧ ∀ P a c, Nat.card (S.Stab (S.cl c.1 (A.diaPt P a c))) = Nat.card (S.Stab c) := by
  first | exact @GlobalTheory.Mem.Col2.diamond_action_on_classes | exact GlobalTheory.Mem.Col2.diamond_action_on_classes | (intros; apply GlobalTheory.Mem.Col2.diamond_action_on_classes <;> assumption)
