-- Prove2me | solution 1 for GlobalTheory.T.tDat_laws_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:15:38.486893+00:00
-- url     : https://prove2.me/submissions/9dd9145d-98e4-457e-b16f-8fc10ecbf5b5

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsOfOkAlt
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_83.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsOfOkStatement
import Theorems.hex_c4.hex_f0.Thm_GlobalTheory_Mem_Col2_TDat_laws_of_ok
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
theorem solution : ∀ {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n} {ST : Finset (HeightOneSpectrum (𝓞 E))} (A : TDat S ST) (T : ℕ), S.Ok → A.Ok T → A.Laws T := by
  first | exact @GlobalTheory.Mem.Col2.TDat.laws_of_ok | exact GlobalTheory.Mem.Col2.TDat.laws_of_ok | (intros; apply GlobalTheory.Mem.Col2.TDat.laws_of_ok <;> assumption)
