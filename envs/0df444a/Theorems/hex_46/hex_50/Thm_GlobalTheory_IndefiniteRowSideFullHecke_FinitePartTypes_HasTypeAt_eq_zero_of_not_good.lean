-- Prove2me | Theorems.hex_46.hex_50.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FinitePartTypes_HasTypeAt_eq_zero_of_not_good
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes.HasTypeAt.eq_zero_of_not_good
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:41:25.015643+00:00
-- url     : https://prove2.me/theorems/46507a24-c369-5c17-9c0b-f6a8ac09eb6f
-- title:
--   Has Type At: eq zero of not good
-- statement:
--   The Has Type At construction uses the eq zero of not good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/FinitePartTypes.lean#L74-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/FinitePartTypes.lean#L74-L85

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (τ : D.what₂.Tau)

theorem GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes.HasTypeAt.eq_zero_of_not_good {S : SPar} (hS : ∀ p q, ¬ GoodPar V.rank p q S) {φ : GA D V → ℂ}
    (h : HasTypeAt θ V τ S φ) : φ = 0 := by sorry
