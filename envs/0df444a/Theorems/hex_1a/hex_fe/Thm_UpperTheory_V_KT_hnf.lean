-- Prove2me | Theorems.hex_1a.hex_fe.Thm_UpperTheory_V_KT_hnf
-- name    : UpperTheory.V.KT.hnf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:20:36.385157+00:00
-- url     : https://prove2.me/theorems/1afe17c5-68bb-4d61-8cef-3587ae4ce08e
-- title:
--   KT: hnf
-- statement:
--   The KT construction uses the hnf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Hnf.lean#L7-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Hnf.lean#L7-L40

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_94.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hnfone
import Definitions.hex_e5.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hnf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder

theorem UpperTheory.V.KT.hnf :
    ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (J : ℕ),
    ∃ S : Finset (Matrix (Fin N) (Fin N) (𝓞 L)), S.card ≤ J ^ (1 + dd L N * N) ∧ ∀ A : Matrix (Fin N) (Fin N) (𝓞 L), A.det ≠ 0 → nrmDet A ≤ J →
      ∃ g : Gm L N, (g : Matrix (Fin N) (Fin N) (𝓞 L)) * A ∈ S := by sorry
