-- Prove2me | Theorems.hex_45.hex_fb.Thm_GlobalTheory_LowFilt_IsOpp_mem_nsmul_of_surj_mod
-- name    : GlobalTheory.LowFilt.IsOpp.mem_nsmul_of_surj_mod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:32:28.915484+00:00
-- url     : https://prove2.me/theorems/45fb9fc1-10af-569f-9d7b-fc355fb887b8
-- title:
--   Is Opp: mem nsmul of surj mod
-- statement:
--   The Is Opp construction uses the mem nsmul of surj mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveModOfSurjectiveModOpposite.lean#L58-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveModOfSurjectiveModOpposite.lean#L58-L103

import Mathlib
import Definitions.hex_46.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfIsometryApply
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntEqFinrankRingOfIntegersMul
import Definitions.hex_aa.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveModOfSurjectiveModOpposite
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
noncomputable section
open GlobalTheory GlobalTheory.LowFilt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LowFilt.IsOpp.mem_nsmul_of_surj_mod {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (D : Datum H) (y : D.La →ₗ[𝓞 E] X) (n : ℕ) (hn : 0 < n) (Z Z' : Submodule (𝓞 E) D.La)
    (h : IsOpp D Z Z') (hr : Module.finrank (𝓞 E) Z = Module.finrank (𝓞 E) X)
    (hs : ∀ x, ∃ b ∈ Z', ∃ e, y b = x + n • e) (b : D.La) (hb : b ∈ Z') (hy : ∃ e, y b = n • e) :
    ∃ e ∈ Z', b = n • e := by sorry
