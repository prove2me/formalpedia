-- Prove2me | Theorems.hex_01.hex_2a.Thm_GlobalTheory_CompanionTheory_RmHol_fderiv_Rm
-- name    : GlobalTheory.CompanionTheory.RmHol.fderiv_Rm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:24:46.471734+00:00
-- url     : https://prove2.me/theorems/012a1640-f923-5b02-83df-25d0c8486e93
-- title:
--   Rm Hol: fderiv Rm
-- statement:
--   The Rm Hol construction uses the fderiv Rm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyLineUnit.lean#L100-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyLineUnit.lean#L100-L118

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_f4.hex_0d.Def_Formalism_GelfandTransference_HadamardGelfand_Highest
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyLineUnit
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RmHol
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RmHol.fderiv_Rm {lam : Fin n → ℤ} (hD : HolRm lam) {g : Mat n} (hg : g ∈ GLs n) (B : Mat n) (i j : Jd n lam) :
    fderiv ℂ (fun x : Mat n => Rm lam x i j) g (g * B) = (Rm lam g * XA lam B) i j := by sorry
