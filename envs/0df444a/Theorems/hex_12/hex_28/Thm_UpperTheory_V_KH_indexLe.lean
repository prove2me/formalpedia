-- Prove2me | Theorems.hex_12.hex_28.Thm_UpperTheory_V_KH_indexLe
-- name    : UpperTheory.V.KH.indexLe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:24:42.1051+00:00
-- url     : https://prove2.me/theorems/1228b5bd-91db-43c5-b178-2a0e138a9e3f
-- title:
--   KH: index Le
-- statement:
--   The KH construction uses the index Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/IndexLe.lean#L6-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/IndexLe.lean#L6-L33

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_10.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_DetNatAbsLeProdL1Norms
import Definitions.hex_70.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_IndexLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.indexLe :
    ∀ (ι : Type) [Finite ι] (v : ι → (ι →₀ ℤ)) (b : ℕ), LinearIndependent ℤ v → (∀ i, l1 (v i) ≤ b) →
      CardLe ((ι →₀ ℤ) ⧸ Submodule.span ℤ (Set.range v)) (b ^ Nat.card ι) := by sorry
