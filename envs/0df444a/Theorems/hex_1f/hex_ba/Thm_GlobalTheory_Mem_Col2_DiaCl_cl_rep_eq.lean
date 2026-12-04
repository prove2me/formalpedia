-- Prove2me | Theorems.hex_1f.hex_ba.Thm_GlobalTheory_Mem_Col2_DiaCl_cl_rep_eq
-- name    : GlobalTheory.Mem.Col2.DiaCl.cl_rep_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:48:41.159388+00:00
-- url     : https://prove2.me/theorems/1fba069d-a773-517b-8a96-07e3d25ab020
-- title:
--   Dia Cl: cl rep eq
-- statement:
--   The Dia Cl construction uses the cl rep eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondActionOnHermitianChartClasses.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondActionOnHermitianChartClasses.lean#L14-L16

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

theorem GlobalTheory.Mem.Col2.DiaCl.cl_rep_eq (c : S.Cl) : S.cl c.1 (S.rep c) = c := by sorry
