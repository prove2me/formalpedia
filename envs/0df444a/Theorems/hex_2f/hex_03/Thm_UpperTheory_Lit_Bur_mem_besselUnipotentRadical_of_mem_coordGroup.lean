-- Prove2me | Theorems.hex_2f.hex_03.Thm_UpperTheory_Lit_Bur_mem_besselUnipotentRadical_of_mem_coordGroup
-- name    : UpperTheory.Lit.Bur.mem_besselUnipotentRadical_of_mem_coordGroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:19:45.854409+00:00
-- url     : https://prove2.me/theorems/2f031e2e-5eba-5e4e-b450-81b23f68f87d
-- title:
--   Bur: mem bessel Unipotent Radical of mem coord Group
-- statement:
--   The Bur construction uses the mem bessel Unipotent Radical of mem coord Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/MemBesselUnipotentRadicalOfMemCoordGroup.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/MemBesselUnipotentRadicalOfMemCoordGroup.lean#L96-L97

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_02.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_MemBesselUnipotentRadicalOfMemCoordGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
set_option maxHeartbeats 1000000

theorem UpperTheory.Lit.Bur.mem_besselUnipotentRadical_of_mem_coordGroup : ∀ {k r : ℕ} {u : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hu : u ∈ Formalism.QuantumDeterminants.Nset k r), u ∈ unipRad (Formalism.QuantumDeterminants.Hpk k r) (colE k r) := by sorry
