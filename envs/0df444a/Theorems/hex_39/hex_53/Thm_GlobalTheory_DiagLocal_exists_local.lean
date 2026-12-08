-- Prove2me | Theorems.hex_39.hex_53.Thm_GlobalTheory_DiagLocal_exists_local
-- name    : GlobalTheory.DiagLocal.exists_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:02:29.92009+00:00
-- url     : https://prove2.me/theorems/3953d272-5f10-5ed2-8902-a5bcaf42a4bd
-- title:
--   Diag Local: exists local
-- statement:
--   The Diag Local construction uses the exists local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdmittedDiagonalIntegralLinearForm.lean#L188-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdmittedDiagonalIntegralLinearForm.lean#L188-L225

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_7a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedDiagonalIntegralLinearForm
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_IdemModTwo_exists_local
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DiagLocal
open MeasureTheory GlobalTheory.DiagForm
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
  GlobalTheory.DiagForm.measAf GlobalTheory.DiagForm.borelAf
attribute [local instance] GlobalTheory.DiagLocal.measLoc
attribute [local instance] GlobalTheory.DiagLocal.borelLoc

theorem GlobalTheory.DiagLocal.exists_local (v : Pl F) : ∃ r₀ : (ι ⊕ ι → AF F) → ℂ, (∀ φ ∈ SB (ι ⊕ ι → Fv F v), Rest (evFin F v) φ r₀) ∧
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∃ μ : Measure (ι → Fv F v), μ.IsAddHaarMeasure ∧
      (∀ φ ∈ SB (ι ⊕ ι → Fv F v), lDiag F ι (tens (evFin F v) φ r₀) = c₀ * ∫ x, φ (Sum.elim x x) ∂μ) ∧
      ∃ φ₀ ∈ SB (ι → Fv F v), ∫ x, φ₀ x * φ₀ x ∂μ ≠ 0 := by sorry
