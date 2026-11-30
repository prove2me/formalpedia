-- Prove2me | Theorems.hex_07.hex_52.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_transferPt
-- name    : Formalism.MainNotions.LocalOrbitGerms.Cls.transferPt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:45:21.516136+00:00
-- url     : https://prove2.me/theorems/07529dac-4d05-5f25-8850-eea5157f6ae4
-- title:
--   Cls: transfer Pt
-- statement:
--   The Cls construction uses the transfer Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalOrbitGerms.lean#L1246-L1274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalOrbitGerms.lean#L1246-L1274

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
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
open MeasureTheory Matrix Formalism.DoubleCosetMeasures Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexConjugate
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Cls
variable {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem Formalism.MainNotions.LocalOrbitGerms.Cls.transferPt (hG : UnipotentProductMeasureInvariant) (hD : OrbitParametrisationsAgree) (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (R : Subring E) (hR : μ (R : Set E) = 1) {n : ℕ} (w : Pt E n) :
    ∃ (μ₁ : Measure (lowW E (tr w).1 (tr w).2)) (μ₂ : Measure (upUniG E (tr w).1.sum)),
      μ₁.IsMulRightInvariant ∧ μ₂.IsMulLeftInvariant ∧ SFinite μ₁ ∧ SFinite μ₂ ∧
      μ₁ (intSub R (lowW E (tr w).1 (tr w).2) : Set (lowW E (tr w).1 (tr w).2)) = 1 ∧
      μ₂ (intSub R (upUniG E (tr w).1.sum) : Set (upUniG E (tr w).1.sum)) = 1 ∧
      ∀ G : Matrix (Fin n) (Fin n) E → E → ℂ,
        ∫ xy : (IL n → E) × (IN w → E), G (uLow xy.1 * w.mat * uUp w xy.2)
            (simpleLow (uLow xy.1) + simpleUp (uUp w xy.2))
            ∂((Measure.pi fun _ : IL n => μ).prod (Measure.pi fun _ : IN w => μ)) =
          ∫ p, G ((A5.orbZ (tr w) p).submatrix (finCongr (tr_sum w).symm) (finCongr (tr_sum w).symm))
            (sLow ((p.1 : GL (Fin (tr w).1.sum) E) : Matrix (Fin (tr w).1.sum) (Fin (tr w).1.sum) E) +
              sUp ((p.2 : GL (Fin (tr w).1.sum) E) : Matrix (Fin (tr w).1.sum) (Fin (tr w).1.sum) E))
            ∂(μ₁.prod μ₂) := by sorry
