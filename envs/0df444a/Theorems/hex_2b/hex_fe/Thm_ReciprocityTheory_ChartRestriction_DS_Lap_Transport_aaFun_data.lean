-- Prove2me | Theorems.hex_2b.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_aaFun_data
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Transport.aaFun_data
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:09:34.414088+00:00
-- url     : https://prove2.me/theorems/2bfeae5e-b978-5662-abb4-a464b082901c
-- title:
--   Transport: aa Fun data
-- statement:
--   The Transport construction uses the aa Fun data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/Transport.lean#L252-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/Transport.lean#L252-L317

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_39.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ToMKMulInv
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
import Definitions.hex_b8.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSF
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_cd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Transport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.Transport

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Transport.aaFun_data {k r : ℕ} {u : Fin k → ℝ}
    {Vp Vp' : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    [NormedAddCommGroup Vp'] [InnerProductSpace ℂ Vp'] [CompleteSpace Vp']
    {z z' : Fin (2 * r + k + 1) → ℂ} {c c' : Fin r → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)}
    {π' : Mat k r → (Vp' →L[ℂ] Vp')} {μW μN μW' μN' : Measure (Mt k r)}
    (hB : IsBData z c u π μW μN) (hB' : IsBData z' c' u π' μW' μN') :
    ∃ (a : Mat k r) (U : Vp ≃ₗᵢ[ℂ] Vp') (κ : ℝ), a ∈ UH (Hpk k r) ∧ 0 < κ ∧
      ∀ (ε : Fin (2 * r + k + 1) → Bool) (Λ : Fin (2 * r + k + 1) → ℝ) (T : S7.KType ε Λ)
        (μ : Fin (2 * r + k + 1) → ℤ) (P : Mat k r) (v₁ v₂ : T.V) (ξ : Vp) (x₀ x : Mat k r),
        aaFun T μ P μW' μN' (Formalism.MainNotions.S.psiGen k r z' c') π' v₁ v₂ (U ξ) x₀ x =
          κ • U (aaFun T μ P μW μN (Formalism.MainNotions.S.psiGen k r z c) π v₁ v₂ ξ (a⁻¹ * x₀) (a⁻¹ * x)) := by sorry
