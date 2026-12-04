-- Prove2me | Theorems.hex_28.hex_ca.Thm_GlobalTheory_DiagForm_lDiag_pureA
-- name    : GlobalTheory.DiagForm.lDiag_pureA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:14:07.826064+00:00
-- url     : https://prove2.me/theorems/28ca7f26-9428-520c-b61e-7caf3befe949
-- title:
--   Diag Form: l Diag pure A
-- statement:
--   The Diag Form construction uses the l Diag pure A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagonalLagrangianInvariantForm.lean#L136-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagonalLagrangianInvariantForm.lean#L136-L145

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.DiagForm
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
attribute [local instance] GlobalTheory.DiagForm.measAf
attribute [local instance] GlobalTheory.DiagForm.borelAf

theorem GlobalTheory.DiagForm.lDiag_pureA (f : SchwartzMap (κ ⊕ κ → mixedEmbedding.mixedSpace F) ℂ)
    {g : (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) → ℂ} (hg : g ∈ SB (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F)) :
    lDiag F κ (pureA F f g) = (∫ v : Vf F κ, g (Sum.elim v v) ∂Measure.addHaar) *
      SchwartzMap.integralCLM ℂ (volume : Measure (Vi F κ)) (compD F κ f) := by sorry
