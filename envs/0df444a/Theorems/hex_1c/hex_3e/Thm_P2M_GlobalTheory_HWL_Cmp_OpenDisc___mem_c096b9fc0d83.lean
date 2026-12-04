-- Prove2me | Theorems.hex_1c.hex_3e.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_c096b9fc0d83
-- name    : P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_c096b9fc0d83
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:46:03.309884+00:00
-- url     : https://prove2.me/theorems/1c3e5b82-b645-5db7-96fa-a0cdccf48859
-- title:
--   P2 M Global Theory HWL Cmp Open Disc   mem c096b9fc0d83: P2 M Global Theory HWL Cmp Open Disc   mem c096b9fc0d83
-- statement:
--   The P2 M Global Theory HWL Cmp Open Disc   mem c096b9fc0d83 construction uses the P2 M Global Theory HWL Cmp Open Disc   mem c096b9fc0d83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L201-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L201-L206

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
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {Γ : GamS P K s LL}

theorem P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_c096b9fc0d83 {R : WSer Γ} (h : LevExp R) :
    ∀ a ∈ convAlg LL (Module.finrank ℚ_[l] ↥(K0 K)),
      φL ↥LL.1 _ (P.PD K).p a ∈ convAlg LL (Module.finrank ℚ_[l] ↥(K0 K)) := by sorry

alias «GlobalTheory».«HWL».«Cmp».«OpenDisc».«φ_mem» := P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_c096b9fc0d83
