-- Prove2me | Theorems.hex_3b.hex_2f.Thm_GlobalTheory_JR_DenseMatch_frequently_of_curve
-- name    : GlobalTheory.JR.DenseMatch.frequently_of_curve
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:14:48.566964+00:00
-- url     : https://prove2.me/theorems/3b2f6be9-6ded-5f19-8157-42bbf804d811
-- title:
--   Dense Match: frequently of curve
-- statement:
--   The Dense Match construction uses the frequently of curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisMatchOfDenseSeparable.lean#L89-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisMatchOfDenseSeparable.lean#L89-L101

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_0d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantImageOpenClosedLocalSectionsStatement
import Definitions.hex_42.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitalIntegralsInvariantLocallyConStatement
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisMatchOfDenseSeparable
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.DenseMatch

theorem GlobalTheory.JR.DenseMatch.frequently_of_curve {Y F : Type} [TopologicalSpace Y] [NontriviallyNormedField F] (γ : F → Y)
    (hγ : Continuous γ) (x₀ : Y) (h0 : γ 0 = x₀) (P : Y → Prop) (hfin : {t | ¬ P (γ t)}.Finite) :
    ∃ᶠ x in 𝓝 x₀, P x := by sorry
