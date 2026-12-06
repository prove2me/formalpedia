-- Prove2me | Theorems.hex_2e.hex_47.Thm_GlobalTheory_GKExtFields_dRep_rep_conj
-- name    : GlobalTheory.GKExtFields.dRep_rep_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:22:59.297735+00:00
-- url     : https://prove2.me/theorems/2e475223-f453-59c5-b64f-cde067d44013
-- title:
--   GKExt Fields: d Rep rep conj
-- statement:
--   The GKExt Fields construction uses the d Rep rep conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CasselmanWallachMultMapEquivariantSobolevContinu.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CasselmanWallachMultMapEquivariantSobolevContinu.lean#L19-L30

import Mathlib
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_89.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKFinOfMemLowT
import Definitions.hex_cc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRepStatement
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_93.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachMultMapEquivariantSobolevContinu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GKExtFields
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem GlobalTheory.GKExtFields.dRep_rep_conj (M : DSModel V S) (τ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ) (w : M.H τ) :
    dRep (M.rep τ) ((M.fr τ)⁻¹ * X * M.fr τ) w = dRep (M.σ τ) X w := by sorry
