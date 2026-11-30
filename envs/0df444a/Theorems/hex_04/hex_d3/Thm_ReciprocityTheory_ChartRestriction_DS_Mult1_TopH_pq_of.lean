-- Prove2me | Theorems.hex_04.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_pq_of
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.pq_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:55:13.498048+00:00
-- url     : https://prove2.me/theorems/04d36ada-d6f3-5c38-957b-2b92006e630d
-- title:
--   Top H: pq of
-- statement:
--   The Top H construction uses the pq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SepMinors.lean#L71-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SepMinors.lean#L71-L97

import Definitions.hex_ef.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HalfRatioLeSegmentBaseOfStd
import Definitions.hex_c1.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_IsTestGTranslate
import Definitions.hex_69.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_DerivSmulConstAll
import Definitions.hex_f6.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CoefficientIntegralPointwise
import Definitions.hex_1a.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HsInnerSmulSmul
import Definitions.hex_b0.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut4
import Definitions.hex_bf.hex_cb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SepMinors
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.pq_of (h0cut : StCut0) (hInv : StInvGroup) (hD1 : StBeEquiv)
    (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hD : IsDiag D) (hX : SqIntG D X)
    (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hγ : IsZFrame k r D.z γ) (C : X.Hs ≃ₗᵢ⋆[ℂ] X.Hs)
    (hC2 : ∀ h ∈ GV k r, ∀ v : X.Hs, C (X.σ h v) = X.σ (th k r γ h)⁻¹ (C v))
    (hI : ∀ a₁ ∈ DDinf D X, ∀ a₂ ∈ DDinf D X, Integrable (beInt D X a₁ a₂) (D.μW.prod D.μN))
    (hIC : ∀ a₁ ∈ DDinf D X, ∀ b₂ ∈ DDinf D X, Integrable (beInt D X (C a₁) b₂) (D.μW.prod D.μN))
    (gi : ∀ a₁ ∈ DDinf D X, ∀ a₂ ∈ DDinf D X, ∀ b₁ ∈ DDinf D X, ∀ b₂ ∈ DDinf D X,
      (ContinuousLinearMap.adjoint (beOp D X b₁ b₂)).comp (beOp D X a₁ a₂) =
        (ContinuousLinearMap.adjoint (beOp D X (C a₁) b₂)).comp (beOp D X (C b₁) a₂))
    {a₁ a₂ b₁ b₂ : X.Hs} (ha₁ : a₁ ∈ DDinf D X) (ha₂ : a₂ ∈ DDinf D X) (hb₁ : b₁ ∈ DDinf D X)
    (hb₂ : b₂ ∈ DDinf D X) {h : Mat k r} (hh : h ∈ UWset k r D.z) :
    (ContinuousLinearMap.adjoint (beOp D X b₁ b₂)).comp ((D.π h).comp (beOp D X a₁ a₂)) =
      (ContinuousLinearMap.adjoint (beOp D X (C a₁) b₂)).comp
        ((D.π (th k r γ h)).comp (beOp D X (C b₁) a₂)) := by sorry
