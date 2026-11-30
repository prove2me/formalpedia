-- Prove2me | Theorems.hex_21.hex_48.Thm_Formalism_L2_FormalSeriesBounds_PhPowP_frob_sum
-- name    : Formalism.L2.FormalSeriesBounds.PhPowP.frob_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:11:21.780424+00:00
-- url     : https://prove2.me/theorems/2148e3ba-f559-5442-97f3-d2d8de178c36
-- title:
--   Ph Pow P: frob sum
-- statement:
--   The Ph Pow P construction uses the frob sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffFirstPairingLinear.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffFirstPairingLinear.lean#L32-L45

import Definitions.hex_8f.hex_ca.Def_Formalism_LocalToGlobal_CharacterGerms_CanonicalGaugeFirstPartialLawEq
import Definitions.hex_7e.hex_8a.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffPowCharFrobenius
import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Theorems.hex_76.hex_84.Thm_Formalism_L2_FormalSeriesBounds_ValuationNonnegativity_frob_sum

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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PhPowP
open PartialDerivEval
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.PhPowP.frob_sum {σ ι : Type} (s : Finset ι) (f : ι → MvPowerSeries σ C) (hf : ∀ i, IntS V (f i))
    (μ : σ →₀ ℕ) : V.MM (coeff μ ((∑ i ∈ s, f i) ^ V.l - ∑ i ∈ s, f i ^ V.l)) := by sorry
