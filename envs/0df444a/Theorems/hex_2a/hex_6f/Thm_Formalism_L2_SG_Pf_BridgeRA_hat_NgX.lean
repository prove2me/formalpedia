-- Prove2me | Theorems.hex_2a.hex_6f.Thm_Formalism_L2_SG_Pf_BridgeRA_hat_NgX
-- name    : Formalism.L2.SG.Pf.BridgeRA.hat_NgX
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:34:29.462774+00:00
-- url     : https://prove2.me/theorems/2a6f28a9-0dc6-566e-b99d-ff92c4820013
-- title:
--   Bridge RA: hat Ng X
-- statement:
--   The Bridge RA construction uses the hat Ng X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/BridgeRA.lean#L118-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/BridgeRA.lean#L118-L199

import Mathlib
import Definitions.hex_0d.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictAll
import Definitions.hex_2e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BridgeRA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.NormCut Formalism.L2.SG.Pf.BridgeRat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BridgeRA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.Pf.BridgeRA.hat_NgX (A : X.B.I.Gf) {u : D.what₂.Word} {Λ : Submodule (𝓞 D.host.E) (VS D).V}
    (hlat : ∀ y, y ∈ Λ ↔ hat X A y ∈ X.B.I.Lf)
    (hfixE : ∀ a, hat X A (X.eX a) = incl X.B.I (X.crd (X.eX a)))
    (hfixF : ∀ a, hat X A (X.fY a) = incl X.B.I (X.crd (X.fY a))) (hTF : ∀ a, (X.Fu u).e a = X.eX a)
    {z : (VS D).V} (hz : z ∈ NgX Λ (gS D) (lf D (X.Fu u)) (lf D (X.Fu u))) :
    hat X A z ∈ Mo X.B.I X.B.g (Set.range X.e0) := by sorry
