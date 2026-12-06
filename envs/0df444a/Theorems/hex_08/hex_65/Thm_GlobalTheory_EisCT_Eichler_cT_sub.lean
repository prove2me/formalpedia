-- Prove2me | Theorems.hex_08.hex_65.Thm_GlobalTheory_EisCT_Eichler_cT_sub
-- name    : GlobalTheory.EisCT.Eichler.cT_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:32:33.819803+00:00
-- url     : https://prove2.me/theorems/08654d51-e6e3-5177-9595-6989f2887492
-- title:
--   Eichler: c T sub
-- statement:
--   The Eichler construction uses the c T sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BruhatCellRationalDecomposition.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BruhatCellRationalDecomposition.lean#L22-L23

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_4b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BruhatCellRationalDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.EisCT GlobalTheory.EisCT.Eichler
variable {E : Type} [Field E] (s : E →+* E)

theorem GlobalTheory.EisCT.Eichler.cT_sub {m p : Type} (M N : Matrix m p E) : cT s (M - N) = cT s M - cT s N := by sorry
