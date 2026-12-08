-- Prove2me | Theorems.hex_22.hex_c2.Thm_GlobalTheory_CompanionTheory_IsoFrameBound_isoFrame_le_wittFrame
-- name    : GlobalTheory.CompanionTheory.IsoFrameBound.isoFrame_le_wittFrame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:35:14.836486+00:00
-- url     : https://prove2.me/theorems/22c2b38f-9236-5080-81d3-60983b51d431
-- title:
--   Iso Frame Bound: iso Frame le witt Frame
-- statement:
--   The Iso Frame Bound construction uses the iso Frame le witt Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsotropicFrameWittBound.lean#L122-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsotropicFrameWittBound.lean#L122-L132

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_3c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameConjugateGramInv
import Definitions.hex_53.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsotropicFrameWittBound
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsoFrameBound
open Formalism.UG (cT)
variable {E : Type} [Field E]

theorem GlobalTheory.CompanionTheory.IsoFrameBound.isoFrame_le_wittFrame : ∀ (D : D7) (V : HSp D) (m : ℕ) (X Y : Matrix (Fin V.rank) (Fin m) D.host.E),
    GlobalTheory.SiegelSet.IsWittFrame D.sp.cm.sig V.gram X Y → ∀ (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E),
    IsIsoFrame V C → r ≤ m := by sorry
