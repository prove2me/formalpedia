-- Prove2me | Theorems.hex_28.hex_b5.Thm_GlobalTheory_DivPtLocal_Count_ker_red
-- name    : GlobalTheory.DivPtLocal.Count.ker_red
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:24:25.95106+00:00
-- url     : https://prove2.me/theorems/28b5ec51-2c6e-54f3-92be-c0c841287f1e
-- title:
--   Count: ker red
-- statement:
--   The Count construction uses the ker red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLocalMatrixDivisionPointQuotient.lean#L49-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLocalMatrixDivisionPointQuotient.lean#L49-L67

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

theorem GlobalTheory.DivPtLocal.Count.ker_red {N : ℕ} (hN : 0 < N) (m n : ℕ) :
    (red w N m n).ker = (locInt w m n).addSubgroupOf (locDiv w N m n) := by sorry
