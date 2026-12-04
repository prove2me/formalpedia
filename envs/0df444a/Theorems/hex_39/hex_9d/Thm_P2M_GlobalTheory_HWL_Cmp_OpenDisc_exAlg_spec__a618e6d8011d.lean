-- Prove2me | Theorems.hex_39.hex_9d.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc_exAlg_spec__a618e6d8011d
-- name    : P2M_GlobalTheory_HWL_Cmp_OpenDisc_exAlg_spec__a618e6d8011d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:46:02.804318+00:00
-- url     : https://prove2.me/theorems/399db435-b5ad-5883-9ef0-7ce7d59434ad
-- title:
--   P2 M Global Theory HWL Cmp Open Disc ex Alg spec  a618e6d8011d: P2 M Global Theory HWL Cmp Open Disc ex Alg spec  a618e6d8011d
-- statement:
--   The P2 M Global Theory HWL Cmp Open Disc ex Alg spec  a618e6d8011d construction uses the P2 M Global Theory HWL Cmp Open Disc ex Alg spec  a618e6d8011d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L123-L126

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_0c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.OpenDisc
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {n : ℕ}

theorem P2M_GlobalTheory_HWL_Cmp_OpenDisc_exAlg_spec__a618e6d8011d (i : ZMod n) {ζ : ↥LL.1} (h : ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) (f : ↥(convAlg LL n)) :
    IsExp ζ (f.1 i) (exAlg i ζ f) := by sorry

alias «GlobalTheory».«HWL».«Cmp».«OpenDisc».«exAlg_spec'» := P2M_GlobalTheory_HWL_Cmp_OpenDisc_exAlg_spec__a618e6d8011d
