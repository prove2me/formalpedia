-- Prove2me | Theorems.hex_00.hex_3f.Thm_GlobalTheory_LeviKCentre_theta_cols
-- name    : GlobalTheory.LeviKCentre.theta_cols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:45:01.266755+00:00
-- url     : https://prove2.me/theorems/003fde4d-a33b-52bd-bb96-4dbd3ec474e0
-- title:
--   Levi KCentre: theta cols
-- statement:
--   The Levi KCentre construction uses the theta cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealLineSecond.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealLineSecond.lean#L19-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_58.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineSecond
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviKCentre
open Matrix

theorem GlobalTheory.LeviKCentre.theta_cols {d R S : ℕ} (θ : Matrix (Fin d) (Fin d) ℂ) (C : Matrix (Fin d) (Formalism.BasicNotions.TH.Ix R S) ℂ)
    (h : θ * C = C * Formalism.BasicNotions.TH.Jm R S) (r₀ : Fin R) (s₀ : Fin S) :
    θ *ᵥ (fun i => C i (.inl r₀)) = (fun i => C i (.inl r₀)) ∧ θ *ᵥ (fun i => C i (.inr s₀)) = -(fun i => C i (.inr s₀)) := by sorry
