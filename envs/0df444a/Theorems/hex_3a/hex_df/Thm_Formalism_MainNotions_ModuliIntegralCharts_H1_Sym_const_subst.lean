-- Prove2me | Theorems.hex_3a.hex_df.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_Sym_const_subst
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.Sym.const_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T10:02:29.927211+00:00
-- url     : https://prove2.me/theorems/3adf5334-0a9d-4b17-b881-7a07f54ba2c7
-- title:
--   Sym: const subst
-- statement:
--   The Sym construction uses the const subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CPfSym.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CPfSym.lean#L99-L101

import Definitions.hex_b6.hex_f1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LegendreSumSt
import Definitions.hex_50.hex_95.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CPfSym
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.MainNotions.ModuliIntegralCharts.H1.Sym
variable {k : Type} [CommRing k]

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.Sym.const_subst {σ τ : Type} [Finite σ] (a : σ → MvPowerSeries τ k) (ha : ∀ s, constantCoeff (a s) = 0)
    (g : MvPowerSeries σ k) : constantCoeff (subst a g) = constantCoeff g := by sorry
