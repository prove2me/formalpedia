-- Prove2me | Theorems.hex_07.hex_53.Thm_GlobalTheory_UnipApprox_exists_rat
-- name    : GlobalTheory.UnipApprox.exists_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:15:42.573462+00:00
-- url     : https://prove2.me/theorems/0753a49b-353a-592b-98b6-abead67af601
-- title:
--   Unip Approx: exists rat
-- statement:
--   The Unip Approx construction uses the exists rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L591-L607
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L591-L607

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable (I : AutInst)
variable {I}

theorem GlobalTheory.UnipApprox.exists_rat {W : Submodule I.E (Fin I.n → I.E)} {e : Matrix (Fin I.n) (Fin I.n) I.E} (he : e * e = e)
    (hW : ∀ x, x ∈ W ↔ e *ᵥ x = x) (γ : (Matrix (Fin I.n) (Fin I.n) I.E)ˣ) (h : Cond (adjE I) e γ.val) :
    ∃ x ∈ I.GFset ∩ I.NA W, toMA I x⁻¹ = diag I γ := by sorry
