-- Prove2me | Theorems.hex_0c.hex_1e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_comp_pre
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.comp_pre
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:26:15.399065+00:00
-- url     : https://prove2.me/theorems/0c1ede0e-138f-5500-8a4e-4675ec97ddff
-- title:
--   Phi CMin: comp pre
-- statement:
--   The Phi CMin construction uses the comp pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinB.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinB.lean#L97-L103

import Definitions.hex_b6.hex_3b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinA
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_44.hex_f6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.comp_pre (η : Y →ₗ[ℤ] ℝ) (σ : E →+* ℂ) (u : 𝓞 E) (a : Y) :
    comp (η ∘ₗ smulZ u) σ a = σ (u : E) * comp η σ a := by sorry
