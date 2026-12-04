-- Prove2me | Theorems.hex_3d.hex_6b.Thm_DiscreteGroups_sglob_DzTw_norm_unit
-- name    : DiscreteGroups.sglob.DzTw.norm_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:34:48.757294+00:00
-- url     : https://prove2.me/theorems/3d6ba257-9014-5582-8ad2-b87e9e883535
-- title:
--   Dz Tw: norm unit
-- statement:
--   The Dz Tw construction uses the norm unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzTwChar.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzTwChar.lean#L24-L26

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_6d.hex_d7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoRes
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_e0.hex_23.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzTw
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
include hi

theorem DiscreteGroups.sglob.DzTw.norm_unit (u : ℤ_[g]ˣ) : ‖((u : ℤ_[g]) : ℚ_[g])‖ = 1 := by sorry
