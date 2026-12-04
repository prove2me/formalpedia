-- Prove2me | Theorems.hex_1d.hex_3a.Thm_GlobalTheory_FunObj_GivenAdm_int_frames
-- name    : GlobalTheory.FunObj.GivenAdm.int_frames
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:40:48.238536+00:00
-- url     : https://prove2.me/theorems/1d3a3d58-a86a-5fc7-834a-ce774f9edbba
-- title:
--   Given Adm: int frames
-- statement:
--   The Given Adm construction uses the int frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L382-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L382-L404

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}
variable {G : GridData L sc} {t : T} {w : Pl D.host.E}

theorem GlobalTheory.FunObj.GivenAdm.int_frames {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {a b : ℕ}
    {Λ : Submodule (𝓞 E) (Fin b → E)} {Λ' : Submodule (𝓞 E) (Fin a → E)} {β : GL (Fin b) (E ⊗[F] Formalism.L2.Herm.Af F)}
    {β' : GL (Fin a) (E ⊗[F] Formalism.L2.Herm.Af F)} (h : IsFrame β Λ) (h' : IsFrame β' Λ') {y : Matrix (Fin a) (Fin b) E}
    (hy : ∀ x ∈ Λ, y *ᵥ x ∈ Λ') (i : Fin a) (j : Fin b) :
    ((β'⁻¹).val * y.map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F)) * β.val) i j ∈ Formalism.L2.Herm.intAf F E := by sorry
