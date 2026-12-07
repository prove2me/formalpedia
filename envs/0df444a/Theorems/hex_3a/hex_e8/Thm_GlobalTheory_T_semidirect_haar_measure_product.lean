-- Prove2me | Theorems.hex_3a.hex_e8.Thm_GlobalTheory_T_semidirect_haar_measure_product
-- name    : GlobalTheory.T.semidirect_haar_measure_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:40:19.416235+00:00
-- url     : https://prove2.me/theorems/3ae807b7-3949-598b-95ed-569408bc28cb
-- title:
--   T: semidirect haar measure product
-- statement:
--   The T construction uses the semidirect haar measure product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectHaarMeasureProductStatement.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectHaarMeasureProductStatement.lean#L11-L27

import Mathlib
import Definitions.hex_61.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectHaarMeasureProduct
import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_63.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectHaarMeasureProductStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory.ThK.LemF.QuotInv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semidirect_haar_measure_product : ∀ (Q L A C : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    [SecondCountableTopology Q] [T2Space Q] [MeasurableSpace Q] [BorelSpace Q]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
    [SecondCountableTopology L] [T2Space L] [MeasurableSpace L] [BorelSpace L]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
    [SecondCountableTopology A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [LocallyCompactSpace C]
    [SecondCountableTopology C] [T2Space C] [MeasurableSpace C] [BorelSpace C]
    (Φ : L × (A × C) ≃ₜ Q),
    (∀ q' : Q, ∃ (l' : L) (f : L → A) (g : L × A → C), Continuous f ∧ Continuous g ∧
      ∀ l a c, Φ (l, (a, c)) * q' = Φ (l * l', (a + f l, c + g (l, a)))) →
    ∀ (α : Q →* Q) (sA : A →+ A) (sC : C →+ C) (kA kC : ℝ≥0), Continuous α → Continuous sA → Continuous sC →
    (∀ l a c, α (Φ (l, (a, c))) = Φ (l, (sA a, sC c))) →
    (∀ ν : Measure A, ν.IsAddHaarMeasure → ν.map sA = kA • ν) →
    (∀ ν : Measure C, ν.IsAddHaarMeasure → ν.map sC = kC • ν) →
    ∀ μ : Measure Q, μ.IsHaarMeasure → μ.map α = (kA * kC) • μ := by sorry
