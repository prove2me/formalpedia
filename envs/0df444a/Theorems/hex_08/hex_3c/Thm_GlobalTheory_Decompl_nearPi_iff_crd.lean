-- Prove2me | Theorems.hex_08.hex_3c.Thm_GlobalTheory_Decompl_nearPi_iff_crd
-- name    : GlobalTheory.Decompl.nearPi_iff_crd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:58:22.279835+00:00
-- url     : https://prove2.me/theorems/083cc68d-1d91-5e03-9ef9-a9466b231c55
-- title:
--   Decompl: near Pi iff crd
-- statement:
--   The Decompl construction uses the near Pi iff crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L216-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L216-L248

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Decompl.nearPi_iff_crd {P : LocPrime l} (AI : LocAinf l P) (LL : FinExt l) (s m : ℕ) (x : RW LL) :
    NearPi AI LL s m x ↔ ∀ i, ∃ c : OCb l,
      (crd (basisO LL) i x).coeff 0 = algebraMap (OCb l) (Cb l) ((AI.εroot s - 1) ^ m * c) := by sorry
