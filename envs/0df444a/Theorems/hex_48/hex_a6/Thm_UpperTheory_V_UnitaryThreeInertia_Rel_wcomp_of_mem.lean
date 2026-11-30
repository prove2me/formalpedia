-- Prove2me | Theorems.hex_48.hex_a6.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_wcomp_of_mem
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.wcomp_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:29:39.866406+00:00
-- url     : https://prove2.me/theorems/48a639d9-7b20-4104-8fb8-e07a020f4572
-- title:
--   Rel: wcomp of mem
-- statement:
--   The Rel construction uses the wcomp of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L101-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L101-L107

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel

theorem UpperTheory.V.UnitaryThreeInertia.Rel.wcomp_of_mem {O σ : Type} [CommRing O] (wt : σ → ℤ) {j : ℤ} {f : MvPowerSeries σ O}
    (hf : f ∈ wtPart O wt j) : wcomp O wt j f = f := by sorry
