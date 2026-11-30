-- Prove2me | Theorems.hex_20.hex_b4.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_sum
-- name    : Formalism.L2.FormalSeriesBounds.VS.Cg.sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:14:51.393511+00:00
-- url     : https://prove2.me/theorems/20b49f60-3118-447c-80dd-f9f77c549791
-- title:
--   Cg: sum
-- statement:
--   The Cg construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsCg.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsCg.lean#L78-L84

import Definitions.hex_8a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsDef
import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Theorems.hex_df.hex_bb.Thm_Formalism_BaseCaseIdentities_HasWt_sum
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  {σ τ : Type} [Finite σ]
variable {A : σ → MvPowerSeries τ C} (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0)
include hA

theorem Formalism.L2.FormalSeriesBounds.VS.Cg.sum {ι : Type} (s : Finset ι) {f g : ι → MvPowerSeries τ C} (h : ∀ i ∈ s, Cg V A (f i) (g i)) :
    Cg V A (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by sorry
