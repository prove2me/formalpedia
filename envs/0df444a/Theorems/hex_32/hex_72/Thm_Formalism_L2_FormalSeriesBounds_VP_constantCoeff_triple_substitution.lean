-- Prove2me | Theorems.hex_32.hex_72.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_triple_substitution
-- name    : Formalism.L2.FormalSeriesBounds.VP.constantCoeff_triple_substitution
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T09:35:26.088577+00:00
-- url     : https://prove2.me/theorems/3272d310-83fe-5f31-a6f1-5a8005c0cb0d
-- title:
--   VP: constant Coeff triple substitution
-- statement:
--   The VP construction uses the constant Coeff triple substitution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantCoeffTripleSubstitution.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantCoeffTripleSubstitution.lean#L29-L34

import Definitions.hex_0d.hex_fc.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValU
import Definitions.hex_87.hex_59.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffTripleSubstitution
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
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ : Type}

theorem Formalism.L2.FormalSeriesBounds.VP.constantCoeff_triple_substitution {a b c : Fin dd → MvPowerSeries τ C} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) (hc : ∀ i, MvPowerSeries.constantCoeff (c i) = 0)
    (q : Fin 3 × Fin dd) : MvPowerSeries.constantCoeff (P3 a b c q) = 0 := by sorry
