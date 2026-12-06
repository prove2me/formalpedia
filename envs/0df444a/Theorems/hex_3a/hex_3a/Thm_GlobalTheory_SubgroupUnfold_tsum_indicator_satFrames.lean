-- Prove2me | Theorems.hex_3a.hex_3a.Thm_GlobalTheory_SubgroupUnfold_tsum_indicator_satFrames
-- name    : GlobalTheory.SubgroupUnfold.tsum_indicator_satFrames
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:21:31.057494+00:00
-- url     : https://prove2.me/theorems/3a3a7bff-7ca9-560f-84e7-432f659033cf
-- title:
--   Subgroup Unfold: tsum indicator sat Frames
-- statement:
--   The Subgroup Unfold construction uses the tsum indicator sat Frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralFundamentalSetConjFiniteIndexSubgroup.lean#L80-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralFundamentalSetConjFiniteIndexSubgroup.lean#L80-L144

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_b3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalIsometryMapsFlagDomainFrames
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SubgroupUnfold
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.SubgroupUnfold.tsum_indicator_satFrames (Y : Data E r) {x0' : Frame Y.Ψ r} {FF' : Set (V (nd Y))}
    (hF' : IsFundSet Y x0' FF') (δ : GL (Fin r) E) (Γ : Subgroup (GL (Fin r) E))
    (hsub : Y.Γ.map (MulAut.conj δ).toMonoidHom ≤ Γ)
    (hidx : (Y.Γ.map (MulAut.conj δ).toMonoidHom).relIndex Γ ≠ 0) (x : Frame Y.Ψ r)
    (hx : ∀ g ∈ Γ, ∃ γ' ∈ Y.Γ, lact (γ'⁻¹ * (δ⁻¹ * g)) x ∈ GlobalTheory.Unfold.satFrames Y x0' FF') :
    ∑' γ : Γ, (GlobalTheory.Unfold.satFrames Y x0' FF').indicator (1 : Frame Y.Ψ r → ℝ≥0∞)
        (lact (δ⁻¹ * (γ : GL (Fin r) E)) x) =
      ((Y.Γ.map (MulAut.conj δ).toMonoidHom).relIndex Γ : ℝ≥0∞) := by sorry
