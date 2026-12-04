-- Prove2me | Theorems.hex_48.hex_22.Thm_Formalism_L2_SG_Pf_LMK_locK_top
-- name    : Formalism.L2.SG.Pf.LMK.locK_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:28:31.697523+00:00
-- url     : https://prove2.me/theorems/482278eb-0f62-5ab4-873e-121f40e9463f
-- title:
--   LMK: loc K top
-- statement:
--   The LMK construction uses the loc K top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L1457-L1487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L1457-L1487

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7} {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)]
    [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.L2.SG.Pf.LMK.locK_top {δ : ∀ p : PlF D, (D.s.atP p).Fp} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (hA : ∀ p, Agree δ M p) (T T' : ℕ) (p : PlF D) {w w' : Point D.host.E D.R.rS}
    {W W' : Point D.host.E (D.R.rS + 1)} {t : D.host.E} (ht : t ≠ 0)
    (hW : W.1 = w.1 ++ [(sgn D (D.R.rS + 1) * t, 1)]) (hW' : W'.1 = w'.1 ++ [(sgn D (D.R.rS + 1) * t, 1)])
    {a a' : Loc.Pt (D.s.atP p).Ep D.R.rS} (ha : modPt δ T T' p w = some a) (ha' : modPt δ T T' p w' = some a') :
    locK M δ T T' p (D.R.rS + 1) W W' =
      thetaT (M p).R (M p).psiR (uS δ p (D.R.rS + 1) 1 * (D.s.atP p).ιE t - tau0 p T T')
        (Formalism.MainNotions.LocalModelPeriodLattices.tr a) (Formalism.MainNotions.LocalModelPeriodLattices.tr a') := by sorry
