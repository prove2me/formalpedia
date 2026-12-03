-- Prove2me | Theorems.hex_20.hex_04.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_linW_const
-- name    : Formalism.L2.FormalSeriesBounds.CEqGen.linW_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T04:03:26.100164+00:00
-- url     : https://prove2.me/theorems/2004bf1f-2b89-52e7-a4ef-defb3b583988
-- title:
--   CEq Gen: lin W const
-- statement:
--   The CEq Gen construction uses the lin W const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives.lean#L19-L25

import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
import Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
open Formalism.L2.FormalSeriesBounds.CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum RowTiePCEqDer ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)

theorem Formalism.L2.FormalSeriesBounds.CEqGen.linW_const {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} (X : RawChart C d I κ) (g : Fin 2) (j : κ) :
    MvPowerSeries.constantCoeff
      (∑ c : I g, X.u g c j • (MvPowerSeries.X (⟨g, c⟩ : WV I) : MvPowerSeries (WV I) C)) = 0 := by sorry
