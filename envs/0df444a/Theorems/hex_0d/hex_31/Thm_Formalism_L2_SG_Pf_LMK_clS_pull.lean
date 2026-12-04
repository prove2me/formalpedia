-- Prove2me | Theorems.hex_0d.hex_31.Thm_Formalism_L2_SG_Pf_LMK_clS_pull
-- name    : Formalism.L2.SG.Pf.LMK.clS_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:28:28.411431+00:00
-- url     : https://prove2.me/theorems/0d318c9b-9168-5413-bd14-ffea1a176cd4
-- title:
--   LMK: cl S pull
-- statement:
--   The LMK construction uses the cl S pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L1188-L1294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L1188-L1294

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

theorem Formalism.L2.SG.Pf.LMK.clS_pull (hMN : ModNorm D) {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p)
    (S : C.HidaSetting D.host.E Wp Wq) (u u' : D.what₂.Word) (hr : S.G.r = D.R.rS) (hg : S.g = Lat.gS D) {i s : ℕ}
    (hs1 : 1 ≤ s) (hsi : s ≤ i) (hir : i ≤ D.R.rS + 1) (hnt : ¬ (i = D.R.rS + 1 ∧ s = 1))
    (Y : Finset (TB.Pt D.host.E)) (hY : ∀ h ∈ Y, TB.level h = i - s) :
    ∃ (P : Type) (_ : Fintype P) (Sy : P → J.LocSys D.host.E (TB.Pt D.host.E)) (a : TB.Pt D.host.E → ℝ),
      (∀ p, ((i = D.R.rS + 1 ∧ s = 1) ∧ PB.IsTopSys (Sy p) Y false) ∨
        (¬ (i = D.R.rS + 1 ∧ s = 1) ∧ PB.IsPull (Sy p) Y s false) ∨ PB.IsOut (Sy p) Y s (i = D.R.rS + 1 ∧ s = 1)) ∧
      (∀ t t', t ≠ 0 → t' ≠ 0 → ∀ h ∈ Y, ∀ h' ∈ Y,
        (J.sysOf (dOf S δ M u u') i s).N t t' h h' = (J.scaleSys a (J.prodSys Sy)).N t t' h h') ∧
      (∀ h ∈ Y, ∀ h' ∈ Y, (J.sysOf (dOf S δ M u u') i s).B h h' = (J.scaleSys a (J.prodSys Sy)).B h h') ∧
      (J.sysOf (dOf S δ M u u') i s).L = ⨅ p, (Sy p).L ∧ (⨅ p, (Sy p).L') ≤ (J.sysOf (dOf S δ M u u') i s).L' := by sorry
