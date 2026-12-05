-- Prove2me | solution 1 for GlobalTheory.T.card_localMatrixDivisionPointQuotient
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:22:22.417021+00:00
-- url     : https://prove2.me/submissions/7854b697-1cc5-44ff-a5a5-6b3a3da9cee4

import Mathlib
import Definitions.hex_f5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLocalMatrixDivisionPointQuotient
import Mathlib
import Definitions.hex_26.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsIotaAt
import Definitions.hex_59.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLocalMatrixDivisionPointQuotientStatement
import Theorems.hex_e8.hex_2d.Thm_GlobalTheory_DivPtLocal_Count_card_locQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (N m n : ℕ), 0 < N → Nat.card (GlobalTheory.DivPtLocal.LocQ w N m n) = Nat.card (w.adicCompletionIntegers E ⧸ Ideal.span {((N : ℕ) : w.adicCompletionIntegers E)}) ^ (m * n) := by
  first | exact @GlobalTheory.DivPtLocal.Count.card_locQ | exact GlobalTheory.DivPtLocal.Count.card_locQ | (intros; apply GlobalTheory.DivPtLocal.Count.card_locQ <;> assumption)
