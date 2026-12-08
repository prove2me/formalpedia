-- Prove2me | Theorems.hex_34.hex_4d.Thm_GlobalTheory_ConeBoundB_exists_seminorm_bound
-- name    : GlobalTheory.ConeBoundB.exists_seminorm_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:24:38.734791+00:00
-- url     : https://prove2.me/theorems/344dcdb3-c6ab-5b5a-aa36-164a359db651
-- title:
--   Cone Bound B: exists seminorm bound
-- statement:
--   The Cone Bound B construction uses the exists seminorm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartTriple.lean#L16-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartTriple.lean#L16-L50

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_78.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEval
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_c2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartTriple
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeBoundB

theorem GlobalTheory.ConeBoundB.exists_seminorm_bound {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : Y → SchwartzMap V ℂ → ℝ)
    (hQ : ∀ y (c : ℂ) f, Q y (c • f) = ‖c‖ * Q y f)
    (hb : ∀ f : ℕ → SchwartzMap V ℂ, (∀ p : Seminorm ℂ (SchwartzMap V ℂ), Continuous p → ∃ C : ℝ, ∀ t, p (f t) ≤ C) →
      ∃ C : ℝ, ∀ t y, Q y (f t) ≤ C) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), ∀ f y, Q y f ≤ C * (s.sup (schwartzSeminormFamily ℂ V ℂ)) f := by sorry
