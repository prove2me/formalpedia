-- Prove2me | Theorems.hex_0e.hex_3c.Thm_GlobalTheory_HatNF_WordL_io_add
-- name    : GlobalTheory.HatNF.WordL.io_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:10:59.397993+00:00
-- url     : https://prove2.me/theorems/0e3c623e-ae15-434c-b2a3-2d24295d661f
-- title:
--   Word L: io add
-- statement:
--   The Word L construction uses the io add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordLDecompositionNfSpan.lean#L64-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordLDecompositionNfSpan.lean#L64-L64

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameStartConstantsNormalFormEmptyWordStatement
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_e6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordLDecompositionNfSpan
import Theorems.hex_c5.hex_09.Thm_Formalism_FourierDecayAlt_P_Fr3_io_add
import Theorems.hex_4c.hex_b9.Thm_Formalism_FourierDecayAlt_P_Fr6_io_add
import Theorems.hex_0c.hex_ff.Thm_Formalism_FourierDecayAlt_P_Fr9_io_add
import Theorems.hex_ab.hex_65.Thm_Formalism_FourierDecayAlt_P_Wd8_io_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.WordL
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {S : Type} [Fintype S] [DecidableEq S]

theorem GlobalTheory.HatNF.WordL.io_add (a b : A) : (io (a + b) : SlopeTestRemainingChoices S A) = io a + io b := by sorry
