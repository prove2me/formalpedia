-- Prove2me | Theorems.hex_1d.hex_b5.Thm_GlobalTheory_Mem_Col2_FullDt_mem_u1int_iff_entry
-- name    : GlobalTheory.Mem.Col2.FullDt.mem_u1int_iff_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:48:34.148611+00:00
-- url     : https://prove2.me/theorems/1db5a309-5169-53a5-8d4c-01c22842b757
-- title:
--   Full Dt: mem u1int iff entry
-- statement:
--   The Full Dt construction uses the mem u1int iff entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemNormOneIntegralIffConjugateValuationsEq.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemNormOneIntegralIffConjugateValuationsEq.lean#L13-L27

import Definitions.hex_fd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneFiniteAdeleDetClassOfIsDetLift
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_f9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormOneIntegralIffConjugateValuationsEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  (hc : Formalism.BasicNotions.CMData F E)

theorem GlobalTheory.Mem.Col2.FullDt.mem_u1int_iff_entry (u : GL (Fin 1) (AfE F E)) :
    u ∈ Formalism.L2.Herm.IntegralUnitGroup hc ↔ u ∈ Formalism.L2.Herm.unitaryOneFiniteAdeles hc ∧ ∀ y : Fin 1 → AfE F E,
      (y 0 ∈ RInt F E ↔ (u : Matrix (Fin 1) (Fin 1) (AfE F E)) 0 0 * y 0 ∈ RInt F E) := by sorry
