-- Prove2me | Theorems.hex_14.hex_7d.Thm_Formalism_L2_SG_Pf_LMK_krOf_join
-- name    : Formalism.L2.SG.Pf.LMK.krOf_join
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:28:28.660844+00:00
-- url     : https://prove2.me/theorems/147d0ce0-81bf-5ad3-8214-ae04dfd6e7fd
-- title:
--   LMK: kr Of join
-- statement:
--   The LMK construction uses the kr Of join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L772-L855
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L772-L855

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
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.LMK.krOf_join (hMN : ModNorm D) {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p) (T T' : ℕ) {m s : ℕ}
    (hs : 1 ≤ s) (hm : m + s ≤ D.R.rS + 1) (hnt : ¬ (m + s = D.R.rS + 1 ∧ s = 1))
    {h h' : TB.Pt D.host.E} (hl : TB.level h = m) (hl' : TB.level h' = m) {w w' : Point D.host.E m}
    (hw : ptOfList m h = some w) (hw' : ptOfList m h' = some w') {t t' : D.host.E} (ht : t ≠ 0) (ht' : t' ≠ 0)
    (P : Finset (PlF D)) {X : Finset D.host.E} (hX : scal w ⊆ X) (hX' : scal w' ⊆ X)
    (htX : sgn D (m + s) * t ∈ X) (htX' : sgn D (m + s) * t' ∈ X) (hP : ∀ p, p ∉ P → Gd δ M p X) :
    KrOf δ M T T' (m + s) (TB.join h s t) (TB.join h' s t') =
      (((phi m h * blkN D 1 h ^ s : ℝ) : ℂ))⁻¹ * (((phi m h' * blkN D 1 h' ^ s : ℝ) : ℂ))⁻¹ *
        ∏ p ∈ P, (pullS M δ T T' (m + s) s p).N t t' h h' := by sorry
