-- Prove2me | Theorems.hex_16.hex_ab.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_intS_of_ps
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjGauge.intS_of_ps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:19:20.115798+00:00
-- url     : https://prove2.me/theorems/16ab763a-1589-501d-b1b9-ab69cda35ac9
-- title:
--   Self Conj Gauge: int S of ps
-- statement:
--   The Self Conj Gauge construction uses the int S of ps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PsOfIntS.lean#L49-L51

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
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
open Formalism.L2.FormalSeriesBounds.SelfConjGauge
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
variable {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.SelfConjGauge.intS_of_ps {f : PowerSeries C} (hf : ∀ n, V.Ge 0 (PowerSeries.coeff n f)) : IntS V f := by sorry
