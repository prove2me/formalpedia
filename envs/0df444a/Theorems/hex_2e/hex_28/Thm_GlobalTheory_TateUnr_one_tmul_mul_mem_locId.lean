-- Prove2me | Theorems.hex_2e.hex_28.Thm_GlobalTheory_TateUnr_one_tmul_mul_mem_locId
-- name    : GlobalTheory.TateUnr.one_tmul_mul_mem_locId
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:23:44.112886+00:00
-- url     : https://prove2.me/theorems/2e28fd82-4ea5-5e30-a885-15b23e79d98e
-- title:
--   Tate Unr: one tmul mul mem loc Id
-- statement:
--   The Tate Unr construction uses the one tmul mul mem loc Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIdealMemIffOrder.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIdealMemIffOrder.lean#L84-L92

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_e3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealCountLeOrder
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealMemIffOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
noncomputable section
open GlobalTheory GlobalTheory.TateUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.TateUnr.one_tmul_mul_mem_locId {v : Pl F} {𝔞 : FractionalIdeal (𝓞 E)⁰ E} {i : E} (hi : i ∈ 𝔞)
    {z : Fv F v ⊗[F] E} (hz : z ∈ intLoc F E v) : (1 : Fv F v) ⊗ₜ[F] i * z ∈ locId v 𝔞 := by sorry
