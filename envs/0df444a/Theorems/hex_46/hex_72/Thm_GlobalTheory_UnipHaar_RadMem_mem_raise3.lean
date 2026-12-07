-- Prove2me | Theorems.hex_46.hex_72.Thm_GlobalTheory_UnipHaar_RadMem_mem_raise3
-- name    : GlobalTheory.UnipHaar.RadMem.mem_raise3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:59.002028+00:00
-- url     : https://prove2.me/theorems/46726c47-5482-5534-88e8-07230cb8c76c
-- title:
--   Rad Mem: mem raise3
-- statement:
--   The Rad Mem construction uses the mem raise3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMemIffWeightRaising.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMemIffWeightRaising.lean#L159-L166

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_7c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffWeightRaising
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar GlobalTheory.Mem.UnipCocompact
noncomputable section
open GlobalTheory GlobalTheory.UnipHaar GlobalTheory.UnipHaar.RadMem
open Matrix

theorem GlobalTheory.UnipHaar.RadMem.mem_raise3 {S : Type} [Ring S] (ε : Fin 3 → S) (X : S) :
    X ∈ raise ε wt3 0 ↔ (ε 0 * X * ε 0 = 0 ∧ ε 1 * X * ε 0 = 0 ∧ ε 2 * X * ε 0 = 0 ∧ ε 1 * X * ε 1 = 0 ∧
      ε 2 * X * ε 1 = 0 ∧ ε 2 * X * ε 2 = 0) := by sorry
