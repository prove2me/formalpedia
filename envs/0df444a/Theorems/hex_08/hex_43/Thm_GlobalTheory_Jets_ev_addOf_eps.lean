-- Prove2me | Theorems.hex_08.hex_43.Thm_GlobalTheory_Jets_ev_addOf_eps
-- name    : GlobalTheory.Jets.ev_addOf_eps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:52:42.912386+00:00
-- url     : https://prove2.me/theorems/0843f59a-8663-4f7d-a892-fe32cb2195ae
-- title:
--   Jets: ev add Of eps
-- statement:
--   The Jets construction uses the ev add Of eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HasSubstAddSqZero.lean#L159-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HasSubstAddSqZero.lean#L159-L187

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_94.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ContinuousPderivDisc
import Definitions.hex_82.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasSubstAddSqZero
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.Jets

theorem GlobalTheory.Jets.ev_addOf_eps :
    ∀ (R : Type) [CommRing R] (d : ℕ) (G : FGLaw R d) (v : Fin d → R) (f : PS R 1 d),
      ev (n := 1) ![addOf (G.mapF (algebraMap R (DualNumber R))) (pt (DualNumber R) d 0)
          (fun i => C (TrivSqZeroExt.inr (v i) : DualNumber R))]
        (MvPowerSeries.map (algebraMap R (DualNumber R)) f) =
      MvPowerSeries.map (algebraMap R (DualNumber R)) f +
        C (DualNumber.eps : DualNumber R) *
          MvPowerSeries.map (algebraMap R (DualNumber R)) (Dof G.F v f) := by sorry
