-- Prove2me | Theorems.hex_2d.hex_0d.Thm_GlobalTheory_CuspQuot_hasCuspImage_of_splitInvariant
-- name    : GlobalTheory.CuspQuot.hasCuspImage_of_splitInvariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:04:12.768921+00:00
-- url     : https://prove2.me/theorems/2d0d9757-cf71-5a31-bcdf-a39c0f32d10c
-- title:
--   Cusp Quot: has Cusp Image of split Invariant
-- statement:
--   The Cusp Quot construction uses the has Cusp Image of split Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCuspImageOfSplitInvariant.lean#L67-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCuspImageOfSplitInvariant.lean#L67-L104

import Mathlib
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_50.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspImageOfSplitInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GlobalTheory.CuspQuot.hasCuspImage_of_splitInvariant (hP : GlobalTheory.Published.CuspidalSpectrumGL) {φ : Sm E a} (h : IsCuspForm φ) (hne : φ ≠ 0)
    (hi : ∀ (t : ℝ) g, φ.1 (splitCentre E a t * g) = φ.1 g) : HasCuspImage φ := by sorry
