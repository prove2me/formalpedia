-- Prove2me | Theorems.hex_05.hex_20.Thm_GlobalTheory_Proof_HoweThetaLiftComponents_eachRowHasThetaLift_of_howe
-- name    : GlobalTheory.Proof.HoweThetaLiftComponents.eachRowHasThetaLift_of_howe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:36:10.289886+00:00
-- url     : https://prove2.me/theorems/05200f82-5c01-4dce-acae-10b4b68e5c93
-- title:
--   Howe Theta Lift Components: each Row Has Theta Lift of howe
-- statement:
--   The Howe Theta Lift Components construction uses the each Row Has Theta Lift of howe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweThetaLiftComponents.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweThetaLiftComponents.lean#L43-L56

import Mathlib
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_c4.hex_a3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaGramMatrix
import Definitions.hex_cf.hex_e4.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaLiftUniqueness
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweThetaLiftComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.HoweThetaLiftComponents
open Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.ThetaExh

theorem GlobalTheory.Proof.HoweThetaLiftComponents.eachRowHasThetaLift_of_howe :
    ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N),
      GlobalTheory.IndefiniteRowSideFullHecke.ThetaGramMatrix.ThetaGramPositiveScalar N A → (∀ i, HoweUp N A i) →
      (∀ i, TypeOrth N A i) → GlobalTheory.IndefiniteRowSideFullHecke.ThetaLiftUniqueness.EachRowHasThetaLift N A := by sorry
