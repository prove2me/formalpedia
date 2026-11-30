-- Prove2me | Theorems.hex_0d.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_btot_range
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.btot_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:48:38.137753+00:00
-- url     : https://prove2.me/theorems/0d96a3da-a761-54f9-85bc-2b7c9b60549a
-- title:
--   TRGap: btot range
-- statement:
--   The TRGap construction uses the btot range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceIntegralRestrict.lean#L196-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceIntegralRestrict.lean#L196-L239

import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
import Definitions.hex_a9.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TotalDegreeBindLeOfLinear
import Definitions.hex_7c.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceIntegralRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
  {Kg : Type*} [TopologicalSpace Kg] [CompactSpace Kg] [MeasurableSpace Kg] [BorelSpace Kg]
  {μ : Measure Kg} [IsFiniteMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopologyEither Kg H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.btot_range (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {Y : Submodule ℂ (TensorProduct ℂ D (Fock n))} [FiniteDimensional ℂ Y]
    (hSK : ∀ (k : Matrix (Fin n) (Fin n) ℂ) (hk : k ∈ Kset ε), ∀ y ∈ Y, wK hD hk y ∈ Y)
    {L : Submodule ℂ D} {φ : Kg → Matrix (Fin n) (Fin n) ℂ} (hφc : Continuous φ) (hφK : ∀ g, φ g ∈ Kset ε)
    {c : Kg → ℂ} (hc : Continuous c)
    (hL : ∀ (s s' : Finset (Fin (n * n))) (u : H),
      ∫ k, (c k * ffMat ε (φ k) s s') • σ (φ k) u ∂μ ∈ L.map D.subtype)
    (hYP : Y ≤ physicalSubspace ε) (y : TSub Y) :
    tsubVal Y ((∫ k, c k • tOp hD hSK (φ k) ∂μ) y) ∈ tensFock (n := n) L ⊓ physicalSubspace ε := by sorry
