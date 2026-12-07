-- Prove2me | Theorems.hex_2b.hex_61.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_TypeKeep_finiteDimensional_coeffs_7a098022eb87
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_TypeKeep_finiteDimensional_coeffs_7a098022eb87
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:30:14.678859+00:00
-- url     : https://prove2.me/theorems/2b619369-36c9-5715-99e1-9223b57183ce
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Const Fin Type Keep finite Dimensional coeffs 7a098022eb87: P2 M Global Theory Companion Theory Hypotheses  Const Fin Type Keep finite Dimensional coeff
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Const Fin Type Keep finite Dimensional coeffs 7a098022eb87 construction uses the P2 M Global Theory Companion Theory Hypotheses  Const Fin Type Keep finite Dimensional coeffs 7a098022eb87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermParabolicKFinite.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermParabolicKFinite.lean#L16-L29

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_5f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RationalUnipotentLeParabolic
import Definitions.hex_1f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicKFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin.TypeKeep
open MeasureTheory GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_TypeKeep_finiteDimensional_coeffs_7a098022eb87 {K W : Type} [Group K] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ K W) : FiniteDimensional ℂ (coeffSpan ρ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConstFin».«TypeKeep».«finiteDimensional_coeffs» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_TypeKeep_finiteDimensional_coeffs_7a098022eb87
