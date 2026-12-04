-- Prove2me | Theorems.hex_20.hex_77.Thm_Formalism_L2_SG_Pf_SatGramActR_tmap_cls
-- name    : Formalism.L2.SG.Pf.SatGramActR.tmap_cls
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:40:10.679289+00:00
-- url     : https://prove2.me/theorems/2077e241-d2ed-5f46-9675-69f71fdfc850
-- title:
--   Sat Gram Act R: tmap cls
-- statement:
--   The Sat Gram Act R construction uses the tmap cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActR.lean#L182-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActR.lean#L182-L188

import Mathlib
import Definitions.hex_5b.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActRRep
import Definitions.hex_cf.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FormHermitianPositive
import Definitions.hex_c8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeviColsPf
import Definitions.hex_5e.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActR
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.NormCut Formalism.L2.SG.Pf.SatGramRep
  Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (x : X.B.I.GA) (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)

theorem Formalism.L2.SG.Pf.SatGramActR.tmap_cls (hN : AutFConjN) (hx : RatLink X x β) (t : GTerm X u u' F0 F0' what₂ rows')
    (hβ : β ∈ Formalism.L2.SG.Saturated.AutF t.lam' (lf D F0')) :
    (tmap x β hN hx t).cls = Quot.mk _ (rmul x β hx hβ t.rep) := by sorry
