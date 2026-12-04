-- Prove2me | Theorems.hex_27.hex_65.Thm_GlobalTheory_Mem_Col2_DiaCl_card_stab_cl
-- name    : GlobalTheory.Mem.Col2.DiaCl.card_stab_cl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:49:14.306218+00:00
-- url     : https://prove2.me/theorems/2765f8be-b3bb-517a-8225-7aaa179de4b7
-- title:
--   Dia Cl: card stab cl
-- statement:
--   The Dia Cl construction uses the card stab cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondActionOnHermitianChartClasses.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondActionOnHermitianChartClasses.lean#L32-L35

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondActionOnHermitianChartClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DiaCl
variable {E K : Type} [Field E] [NumberField E] [Field K] {n : ℕ} {S : GStep E K n}
  {ST : Finset (HeightOneSpectrum (𝓞 E))} {A : TDat S ST} {T : ℕ}

theorem GlobalTheory.Mem.Col2.DiaCl.card_stab_cl (b : S.β) (d : S.D b) :
    Nat.card (S.Stab (S.cl b d)) = Nat.card (MulAction.stabilizer (S.G b) d) := by sorry
