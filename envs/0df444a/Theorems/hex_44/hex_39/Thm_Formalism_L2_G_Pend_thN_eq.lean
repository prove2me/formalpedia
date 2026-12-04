-- Prove2me | Theorems.hex_44.hex_39.Thm_Formalism_L2_G_Pend_thN_eq
-- name    : Formalism.L2.G.Pend.thN_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:45:05.09708+00:00
-- url     : https://prove2.me/theorems/443902fa-efb6-5f33-bf10-7e01556d9758
-- title:
--   Pend: th N eq
-- statement:
--   The Pend construction uses the th N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesLaw.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesLaw.lean#L35-L38

import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
  (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)

theorem Formalism.L2.G.Pend.thN_eq (j : ℕ) (c : X.Lv.comp j) (L : (X.Pj j).Tup) (La' : X.Lt (j + 1)) :
    thFN X Kc hfin (thGeo X Kc hfin ThR) j (c, L) La' =
      MvPowerSeries.C ((kapG X Kc j c (delt X hfin j c L))⁻¹) * SA X Kc j (gamAt X j c (delt X hfin j c L))
        (ThR j (c, (X.Lv.lev j c).smul (delt X hfin j c L)⁻¹ L) La') := by sorry
