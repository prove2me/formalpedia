-- Prove2me | Theorems.hex_2c.hex_31.Thm_GlobalTheory_DivPtLocal_Count_natCast_ne_zero
-- name    : GlobalTheory.DivPtLocal.Count.natCast_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:23:49.614765+00:00
-- url     : https://prove2.me/theorems/2c311cb9-68f4-5aaa-a321-5b0e9914aae3
-- title:
--   Count: nat Cast ne zero
-- statement:
--   The Count construction uses the nat Cast ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLocalMatrixDivisionPointQuotient.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLocalMatrixDivisionPointQuotient.lean#L27-L30

import Mathlib
import Definitions.hex_26.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsIotaAt
import Definitions.hex_f5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLocalMatrixDivisionPointQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.DivPtLocal GlobalTheory.DivPtLocal.Count
variable {E : Type} [Field E] [NumberField E] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.DivPtLocal.Count.natCast_ne_zero {N : ℕ} (hN : 0 < N) : (N : w.adicCompletion E) ≠ 0 := by sorry
