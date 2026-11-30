-- Prove2me | Theorems.hex_07.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gi_of
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.gi_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:54:25.58353+00:00
-- url     : https://prove2.me/theorems/0743e9fe-4cd4-5aef-a652-9abfd92bfa42
-- title:
--   Top H: gi of
-- statement:
--   The Top H construction uses the gi of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SepMinors.lean#L36-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SepMinors.lean#L36-L69

import Definitions.hex_ef.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HalfRatioLeSegmentBaseOfStd
import Definitions.hex_c1.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_IsTestGTranslate
import Definitions.hex_69.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_DerivSmulConstAll
import Definitions.hex_f6.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CoefficientIntegralPointwise
import Definitions.hex_1a.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HsInnerSmulSmul
import Definitions.hex_b0.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut4
import Definitions.hex_bf.hex_cb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SepMinors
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
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.gi_of (hIn : UnitaryGroupStructuralFacts) (hXi : XiExists) (hSm : StSmooth) (h1p : StCut1p) (h2 : StCut2) (hBI : StBetaInf)
    (hSB : StSymBeta) (h4c : StInvCC) (h0 : StSchurG) (h1 : StPairs) (h1' : StBeConv)
    (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hD : IsDiag D) (hX : SqIntG D X) (ha : aM k r ≤ X.a)
    {d : ℝ} (hd : IsFdegG D X d) {c : ℝ} (hc : 0 < c)
    (hcB : ∀ F F' : Mat k r → (Wp →L[ℂ] Wp), InCC (X.a - AG k r - 1) 5 F → InCC (X.a - AG k r - 1) 5 F' →
      beta D F F' = (c : ℂ) * betaInf D F F')
    (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hγ : IsZFrame k r D.z γ) (C : X.Hs ≃ₗᵢ⋆[ℂ] X.Hs)
    (hC1 : ∀ g ∈ GV k r, ∀ x y : X.Hs, ⟪y, X.σ (th k r γ g) x⟫_ℂ = ⟪C x, X.σ g (C y)⟫_ℂ)
    (hCm : ∀ u ∈ Vfl X, C u ∈ VflA X (X.a - AG k r - 1))
    {a₁ a₂ b₁ b₂ : X.Hs} (ha₁ : a₁ ∈ DDinf D X) (ha₂ : a₂ ∈ DDinf D X) (hb₁ : b₁ ∈ DDinf D X)
    (hb₂ : b₂ ∈ DDinf D X) :
    (ContinuousLinearMap.adjoint (beOp D X b₁ b₂)).comp (beOp D X a₁ a₂) =
      (ContinuousLinearMap.adjoint (beOp D X (C a₁) b₂)).comp (beOp D X (C b₁) a₂) := by sorry
