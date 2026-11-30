-- Prove2me | Theorems.hex_24.hex_19.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_repr_smul_expand
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.repr_smul_expand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:55:45.673401+00:00
-- url     : https://prove2.me/theorems/2419abb1-544f-5c02-8977-7eaaed19dc57
-- title:
--   Phi CMin: repr smul expand
-- statement:
--   The Phi CMin construction uses the repr smul expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinK.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinK.lean#L46-L54

import Definitions.hex_98.hex_d5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinR
import Definitions.hex_47.hex_b9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinI
import Definitions.hex_59.hex_51.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinC
import Definitions.hex_29.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinE
import Definitions.hex_91.hex_dc.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinF
import Definitions.hex_d4.hex_75.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCTie
import Definitions.hex_1d.hex_9e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinK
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
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts Matrix
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y] {d : ℕ}

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.repr_smul_expand (b : Basis (Fin d) ℤ Y) (u : 𝓞 E) (y : Y) (a : Fin d) :
    (b.repr (u • y) a : ℝ) = ∑ j, (b.repr y j : ℝ) * (b.repr (u • b j) a : ℝ) := by sorry
