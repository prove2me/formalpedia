-- Prove2me | Theorems.hex_31.hex_0f.Thm_P2M_UpperTheory_Lit_Car_weakA__1d002a2df2a0
-- name    : P2M_UpperTheory_Lit_Car_weakA__1d002a2df2a0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:33:02.282429+00:00
-- url     : https://prove2.me/theorems/310f966c-8edb-58b4-9fe0-8ad47c4b779f
-- title:
--   P2 M Upper Theory Lit Car weak A  1d002a2df2a0: P2 M Upper Theory Lit Car weak A  1d002a2df2a0
-- statement:
--   The P2 M Upper Theory Lit Car weak A  1d002a2df2a0 construction uses the P2 M Upper Theory Lit Car weak A  1d002a2df2a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CuspidalSupport/CuspOfCq.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CuspidalSupport/CuspOfCq.lean#L47-L48

import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_c9.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PstAndWdAtOfIsRegAlg_127de3d2cd85db43
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_0a.hex_8e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_CuspOfCq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car

theorem P2M_UpperTheory_Lit_Car_weakA__1d002a2df2a0 {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
    (h : GaloisRepresentationsWeak N A) : GaloisRepresentationsWeak N A := by sorry

alias «UpperTheory».«Lit».«Car».«weakA'» := P2M_UpperTheory_Lit_Car_weakA__1d002a2df2a0
