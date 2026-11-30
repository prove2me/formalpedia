-- Prove2me | Theorems.hex_1c.hex_0a.Thm_GlobalTheory_ConjDS_cj_cjOp
-- name    : GlobalTheory.ConjDS.cj_cjOp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:32:35.21545+00:00
-- url     : https://prove2.me/theorems/1c0a1711-a3ee-56d3-8b7d-ad617d602175
-- title:
--   Conj DS: cj cj Op
-- statement:
--   The Conj DS construction uses the cj cj Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesModelOfDualParameter.lean#L54-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesModelOfDualParameter.lean#L54-L54

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjDS
open Matrix Formalism.REAL Formalism.QuantumDeterminants
variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {H}

theorem GlobalTheory.ConjDS.cj_cjOp (A : H →L[ℂ] H) (x : Cj H) : cj H (cjOp A x) = A (cj H x) := by sorry
