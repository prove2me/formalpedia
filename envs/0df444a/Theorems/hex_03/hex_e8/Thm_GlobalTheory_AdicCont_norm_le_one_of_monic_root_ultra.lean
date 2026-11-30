-- Prove2me | Theorems.hex_03.hex_e8.Thm_GlobalTheory_AdicCont_norm_le_one_of_monic_root_ultra
-- name    : GlobalTheory.AdicCont.norm_le_one_of_monic_root_ultra
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:15:40.583102+00:00
-- url     : https://prove2.me/theorems/03e85a9c-bb1e-561a-b1f2-e3027f3d038b
-- title:
--   Adic Cont: norm le one of monic root ultra
-- statement:
--   The Adic Cont construction uses the norm le one of monic root ultra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousRingHomFiniteDvrToPadicAlgClosure.lean#L9-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousRingHomFiniteDvrToPadicAlgClosure.lean#L9-L35

import Mathlib
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_a0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousRingHomFiniteDvrToPadicAlgClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial
noncomputable section
open GlobalTheory GlobalTheory.AdicCont

theorem GlobalTheory.AdicCont.norm_le_one_of_monic_root_ultra {K : Type} [NormedField K] [IsUltrametricDist K]
    (P : K[X]) (hm : P.Monic) (hc : ∀ i, ‖P.coeff i‖ ≤ 1) {y : K} (hy : P.eval y = 0) : ‖y‖ ≤ 1 := by sorry
