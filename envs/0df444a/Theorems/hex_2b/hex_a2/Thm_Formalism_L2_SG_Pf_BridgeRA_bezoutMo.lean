-- Prove2me | Theorems.hex_2b.hex_a2.Thm_Formalism_L2_SG_Pf_BridgeRA_bezoutMo
-- name    : Formalism.L2.SG.Pf.BridgeRA.bezoutMo
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:26:53.454978+00:00
-- url     : https://prove2.me/theorems/2ba22b27-1d02-55c7-b2ab-7284e8ed9700
-- title:
--   Bridge RA: bezout Mo
-- statement:
--   The Bridge RA construction uses the bezout Mo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/BridgeRA.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/BridgeRA.lean#L16-L34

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

theorem Formalism.L2.SG.Pf.BridgeRA.bezoutMo {v : VA X.B.I} (hv : v ∈ X.B.I.Lf) {N : ℕ} (hN : Nat.Coprime N X.B.g)
    (h : (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • v ∈ Mo X.B.I X.B.g (Set.range X.e0)) :
    v ∈ Mo X.B.I X.B.g (Set.range X.e0) := by sorry
