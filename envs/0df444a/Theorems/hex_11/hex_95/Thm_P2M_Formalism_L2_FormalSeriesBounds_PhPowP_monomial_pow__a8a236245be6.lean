-- Prove2me | Theorems.hex_11.hex_95.Thm_P2M_Formalism_L2_FormalSeriesBounds_PhPowP_monomial_pow__a8a236245be6
-- name    : P2M_Formalism_L2_FormalSeriesBounds_PhPowP_monomial_pow__a8a236245be6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:37.661126+00:00
-- url     : https://prove2.me/theorems/1195b74f-b1e0-5976-83e3-c9429aa7fc21
-- title:
--   P2 M Formalism L2 Formal Series Bounds Ph Pow P monomial pow  a8a236245be6: P2 M Formalism L2 Formal Series Bounds Ph Pow P monomial pow  a8a236245be6
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Ph Pow P monomial pow  a8a236245be6 construction uses the P2 M Formalism L2 Formal Series Bounds Ph Pow P monomial pow  a8a236245be6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffFirstPairingLinear.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffFirstPairingLinear.lean#L47-L53

import Definitions.hex_8f.hex_ca.Def_Formalism_LocalToGlobal_CharacterGerms_CanonicalGaugeFirstPartialLawEq
import Definitions.hex_7e.hex_8a.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffPowCharFrobenius
import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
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

theorem P2M_Formalism_L2_FormalSeriesBounds_PhPowP_monomial_pow__a8a236245be6 {σ : Type} (β : σ →₀ ℕ) (a : C) :
    ∀ n : ℕ, (monomial β a) ^ n = monomial (n • β) (a ^ n)
  := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«PhPowP».«monomial_pow'» := P2M_Formalism_L2_FormalSeriesBounds_PhPowP_monomial_pow__a8a236245be6
