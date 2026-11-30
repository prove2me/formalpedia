-- Prove2me | Theorems.hex_3b.hex_1d.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_pt
-- name    : Formalism.L2.FormalSeriesBounds.VP.actAt_pt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T09:45:45.653151+00:00
-- url     : https://prove2.me/theorems/3b1d6bdc-40e6-4f6b-82fb-330113672b3a
-- title:
--   VP: act At pt
-- statement:
--   The VP construction uses the act At pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantCoeffTripleSubstitution.lean#L139-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantCoeffTripleSubstitution.lean#L139-L145

import Definitions.hex_0d.hex_fc.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValU
import Definitions.hex_87.hex_59.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffTripleSubstitution
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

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
variable (Y : FBChart C V O dd)
variable {a b : Fin dd → MvPowerSeries τ C} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
  (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0)
include ha hb

theorem Formalism.L2.FormalSeriesBounds.VP.actAt_pt (x : O) (g : Fin 2) (i : Fin dd) :
    MvPowerSeries.subst (P2 a b) (actAt Y x (pt C dd g) i) = actAt Y x (fun j => P2 a b (g, j)) i := by sorry
