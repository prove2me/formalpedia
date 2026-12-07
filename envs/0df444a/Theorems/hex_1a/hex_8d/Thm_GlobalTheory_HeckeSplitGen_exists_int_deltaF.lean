-- Prove2me | Theorems.hex_1a.hex_8d.Thm_GlobalTheory_HeckeSplitGen_exists_int_deltaF
-- name    : GlobalTheory.HeckeSplitGen.exists_int_deltaF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:36:15.526333+00:00
-- url     : https://prove2.me/theorems/1a8d613f-92a6-5b12-9a77-7d8dcbeb5896
-- title:
--   Hecke Split Gen: exists int delta F
-- statement:
--   The Hecke Split Gen construction uses the exists int delta F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSplitCongruenceIdelesOfFinPartEqOne.lean#L122-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSplitCongruenceIdelesOfFinPartEqOne.lean#L122-L137

import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_ce.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSplitCongruenceIdelesOfFinPartEqOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSplitGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeSplitGen.exists_int_deltaF {σ : E →ₐ[F] E} (h : IsCMExt F E σ) : ∃ (δ : 𝓞 E) (Δ : 𝓞 F), σ (δ : E) = -δ ∧
    (δ : E) ≠ 0 ∧ algebraMap F E Δ = δ * δ := by sorry
