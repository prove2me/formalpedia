-- Prove2me | Theorems.hex_31.hex_a6.Thm_QEC_Coding_BDL26FirstZeroQVertexTower_actual_X_dressed_Z
-- name    : QEC.Coding.BDL26FirstZeroQVertexTower.actual_X_dressed_Z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:09:01.370186+00:00
-- url     : https://prove2.me/theorems/31a68686-7d2b-4df1-891d-3bfe1b443e8b
-- title:
--   BDL26 First Zero QVertex Tower: actual X dressed Z
-- statement:
--   The BDL26 First Zero QVertex Tower construction uses the actual X dressed Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/FirstZeroQVertexTower.lean#L449-L453
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/FirstZeroQVertexTower.lean#L449-L453

import Definitions.hex_0a.hex_98.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_FirstZeroEmptySuffix
import Definitions.hex_3f.hex_68.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_FirstZeroQVertexTower
import Theorems.hex_6d.hex_59.Thm_QEC_Coding_BDL26ActualFailureReadout_actual_X_dressed_Z
import Theorems.hex_b1.hex_21.Thm_QEC_Coding_BDL26FirstZeroEmptySuffix_actual_X_dressed_Z
import Theorems.hex_8f.hex_76.Thm_QEC_Coding_BDL26FirstZeroFaceEndpoint_actual_X_dressed_Z

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26FirstZeroQVertexTower
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26IndexedDecoder BDL26OwnerIncidenceMasks BDL26HistorySyndromeSensitivity
open BDL26HistoryErrorTelescoping BDL26HistoryLogicalResidual
open BDL26RZMap1CoordinateBridge BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26LevelTwoCode BDL26LevelTwoDistance BDL26TannerLocalRegularity
open BDL26TransposedStoppedDecoder MultiscaleDecoder PauliSymplectic
open BDL26CSSHamiltonian BDL26ActualFailureReadout
open scoped Classical BigOperators
open QEC.Semantics BDL26PairedDecoderPhase

theorem QEC.Coding.BDL26FirstZeroQVertexTower.actual_X_dressed_Z (S : OddScale) (n : Nat) (s : Visible S n)
    (q : Physical S (n+2)) (t : Tower S n q) (hs : firstReadout S n s.1=0) :
    (BDL26CSSDaviesLocality.coupling S (n+2) q .x*BDL26PairedDecoderChannel.dressedZ S n-
      BDL26PairedDecoderChannel.dressedZ S n*BDL26CSSDaviesLocality.coupling S (n+2) q .x)*atom S n s=0 := by sorry
