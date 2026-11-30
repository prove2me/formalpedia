-- Prove2me | Theorems.hex_47.hex_a6.Thm_GlobalTheory_GeoActCompare_TameAB_swapAE_mem
-- name    : GlobalTheory.GeoActCompare.TameAB.swapAE_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:26:03.20848+00:00
-- url     : https://prove2.me/theorems/47a619e1-1ddd-560a-9fc2-d2d20aa9eb81
-- title:
--   Tame AB: swap AE mem
-- statement:
--   The Tame AB construction uses the swap AE mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameProductCharacterInverse.lean#L38-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameProductCharacterInverse.lean#L38-L51

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameAB
variable {D : D7}

theorem GlobalTheory.GeoActCompare.TameAB.swapAE_mem {z : Af D.host.F ⊗[D.host.F] D.host.E} (hz : z ∈ intAE D) : swapAE D z ∈ LatticeBasisLifts.OAf D := by sorry
