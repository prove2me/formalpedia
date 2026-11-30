-- Prove2me | Theorems.hex_3d.hex_b0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_openCone_equivFin_58b9055fab4b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_openCone_equivFin_58b9055fab4b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:08:55.226135+00:00
-- url     : https://prove2.me/theorems/3db039e9-1007-5c8c-9b65-6bfc3c97b00a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones open Cone equiv Fin 58b9055fab4b: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones open Cone equiv Fin 58b9055fab4b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones open Cone equiv Fin 58b9055fab4b construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones open Cone equiv Fin 58b9055fab4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniConeDecomposition.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniConeDecomposition.lean#L19-L38

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_bb.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniConeDecomposition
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
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_openCone_equivFin_58b9055fab4b {F : Type} [Field F] [CharZero F] (s : Finset F) :
    openCone (fun i : Fin s.card => (s.equivFin.symm i : F)) = coneOn s := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«openCone_equivFin» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_openCone_equivFin_58b9055fab4b
