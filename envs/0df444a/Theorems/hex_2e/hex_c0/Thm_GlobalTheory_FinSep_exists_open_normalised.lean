-- Prove2me | Theorems.hex_2e.hex_c0.Thm_GlobalTheory_FinSep_exists_open_normalised
-- name    : GlobalTheory.FinSep.exists_open_normalised
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:06:26.357777+00:00
-- url     : https://prove2.me/theorems/2ec051e1-07ba-504c-85ed-795e968b64e1
-- title:
--   Fin Sep: exists open normalised
-- statement:
--   The Fin Sep construction uses the exists open normalised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparatePointsSmoothFiniteSpan.lean#L12-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparatePointsSmoothFiniteSpan.lean#L12-L36

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_68.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparatePointsSmoothFiniteSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.FinSep

theorem GlobalTheory.FinSep.exists_open_normalised {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (C : Subgroup G) (hC : IsCompact (C : Set G)) (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    ∃ W : Subgroup G, IsOpen (W : Set G) ∧ W ≤ U ∧ ∀ c ∈ C, ∀ w ∈ W, c * w * c⁻¹ ∈ W := by sorry
