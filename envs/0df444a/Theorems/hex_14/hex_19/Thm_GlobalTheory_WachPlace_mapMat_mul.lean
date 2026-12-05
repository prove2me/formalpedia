-- Prove2me | Theorems.hex_14.hex_19.Thm_GlobalTheory_WachPlace_mapMat_mul
-- name    : GlobalTheory.WachPlace.mapMat_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:23:10.512668+00:00
-- url     : https://prove2.me/theorems/14195bba-9ef1-5577-895e-e7cb6454ff21
-- title:
--   Wach Place: map Mat mul
-- statement:
--   The Wach Place construction uses the map Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSlotsGlobal.lean#L103-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSlotsGlobal.lean#L103-L119

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_7c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwFonCmpTies
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_97.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantWachModuleBasisOfNonnegJumpsStatement
import Definitions.hex_cd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixCofactorEqQPowFrameStatement
import Definitions.hex_18.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactorStatement
import Definitions.hex_e4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWachModuleMapMatrixReductionCommStatement
import Definitions.hex_1c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachModuleMapMatrixCompMulStatement
import Definitions.hex_32.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximalStatement
import Definitions.hex_be.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContinuousCrystallineMatrixRepOfIntertwinesDetStatement
import Definitions.hex_ff.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatGoodOfBlockExtensionTwistStatement
import Definitions.hex_88.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedLocalSituationOfEmbeddingStatement
import Definitions.hex_a5.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSlotsGlobal
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachPlace
variable {D : D7} {HW : HWOf D.loc} (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) {l : ℕ} [Fact l.Prime]
  {K LL : FinExt l} (hA : CaseA K LL)

theorem GlobalTheory.WachPlace.mapMat_mul {n n' n'' : ℕ} {r : ↥(GK K) →* GL (Fin n) ↥(OL LL)} {r' : ↥(GK K) →* GL (Fin n') ↥(OL LL)}
    {r'' : ↥(GK K) →* GL (Fin n'') ↥(OL LL)} {hr : Cont r} {hr' : Cont r'} {hr'' : Cont r''}
    {b : Module.Basis (Fin n) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) ↥(((HW l).W K 1 LL hA.2.2).N (latOf r hr))}
    {b' : Module.Basis (Fin n') (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) ↥(((HW l).W K 1 LL hA.2.2).N (latOf r' hr'))}
    {b'' : Module.Basis (Fin n'') (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) ↥(((HW l).W K 1 LL hA.2.2).N (latOf r'' hr''))}
    {a : Mx ↥(OL LL) n' n} {ha : Tw r r' a} {a' : Mx ↥(OL LL) n'' n'} {ha' : Tw r' r'' a'} {a'' : Mx ↥(OL LL) n'' n} {ha'' : Tw r r'' a''}
    {A : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Mx (↥(OL LL))⟦X⟧ n' n} {A' : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Mx (↥(OL LL))⟦X⟧ n'' n'} {A'' : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Mx (↥(OL LL))⟦X⟧ n'' n}
    (h : IsMapMat ((HW l).W K 1 LL hA.2.2) (homOf hr hr' a ha) b b' A) (h' : IsMapMat ((HW l).W K 1 LL hA.2.2) (homOf hr' hr'' a' ha') b' b'' A')
    (h'' : IsMapMat ((HW l).W K 1 LL hA.2.2) (homOf hr hr'' a'' ha'') b b'' A'') (e : a'' = a' * a) (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) :
    (A'' i).map (PowerSeries.map (residue ↥(OL LL))) = (A' i).map (PowerSeries.map (residue ↥(OL LL))) * (A i).map (PowerSeries.map (residue ↥(OL LL))) := by sorry
