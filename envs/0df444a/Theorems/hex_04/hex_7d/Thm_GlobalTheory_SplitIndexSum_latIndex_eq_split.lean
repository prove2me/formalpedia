-- Prove2me | Theorems.hex_04.hex_7d.Thm_GlobalTheory_SplitIndexSum_latIndex_eq_split
-- name    : GlobalTheory.SplitIndexSum.latIndex_eq_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:15:32.278991+00:00
-- url     : https://prove2.me/theorems/047d5171-1690-54ab-9532-352a11d731e4
-- title:
--   Split Index Sum: lat Index eq split
-- statement:
--   The Split Index Sum construction uses the lat Index eq split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPlaceLatticeIndexSumLeZetaSqSubOne.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPlaceLatticeIndexSumLeZetaSqSubOne.lean#L64-L73

import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_a6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLeStatement
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_ea.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotentStatement
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexStandardLatticeTransposeInvDvrStatement
import Definitions.hex_ef.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlIntegralInvMulOfLatticeMapEqStatement
import Definitions.hex_f1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeIndexSplitPlaceEqProductLocalStatement
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_93.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceLatticeIndexSumLeZetaSqSubOne
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.SplitHecke
noncomputable section
open GlobalTheory GlobalTheory.SplitIndexSum
open GlobalTheory.AdelicLatMove (mt_mul mt_one)

theorem GlobalTheory.SplitIndexSum.latIndex_eq_split : ∀ {D : D7} (e : AE D) (v : HeightOneSpectrum (𝓞 D.host.F)) (π : AE D →+* Fv D.host.F v),
    IsSplitIdem D e → Chart e v π → ∀ (W : HSp D) (β : GL (Fin W.rank) (Fv D.host.F v)), Frame W e π β →
    ∀ g : GA D W, SuppAt e W g →
      latIndex W g = (movLat (Ov D v) (Fv D.host.F v) (rho W π β g)).toAddSubgroup.relIndex
          (stdLat (Ov D v) (Fv D.host.F v) W.rank).toAddSubgroup *
        (stdLat (Ov D v) (Fv D.host.F v) W.rank).toAddSubgroup.relIndex
          (movLat (Ov D v) (Fv D.host.F v) (rho W π β g)).toAddSubgroup := by sorry
