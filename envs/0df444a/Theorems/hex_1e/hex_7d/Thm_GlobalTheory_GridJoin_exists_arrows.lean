-- Prove2me | Theorems.hex_1e.hex_7d.Thm_GlobalTheory_GridJoin_exists_arrows
-- name    : GlobalTheory.GridJoin.exists_arrows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:56:53.18054+00:00
-- url     : https://prove2.me/theorems/1e7dc415-ae61-5336-9be9-6e0e536a23f0
-- title:
--   Grid Join: exists arrows
-- statement:
--   The Grid Join construction uses the exists arrows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTestGridArrowsVacuaIntertwiners.lean#L36-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTestGridArrowsVacuaIntertwiners.lean#L36-L128

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_f2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWRepOfNegSp
import Definitions.hex_85.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsVacX
import Definitions.hex_35.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNonzeroRealIntertwinerGridArrowStatement
import Definitions.hex_6b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilRowArrow
import Definitions.hex_3e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsVacThRows
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowArrowExistsCommonRealIntertwinerStatement
import Definitions.hex_0b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsWeilOfEq
import Definitions.hex_51.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsVacOfNodeAgree
import Definitions.hex_11.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsColIntertwiner
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWrepOfEq
import Definitions.hex_59.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsVacTrueOfAgree
import Definitions.hex_a5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDownArrowRealIntertwinerWithAdjointStatement
import Definitions.hex_4c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepCharactersEqGridRowZeroRanks
import Definitions.hex_78.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainIntertwinersRowZeroUnitVacua
import Definitions.hex_cd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGridCosetDataEqWeilCosetVectorsStatement
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTestGridArrowsVacuaIntertwiners
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_50.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_dn
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin

theorem GlobalTheory.GridJoin.exists_arrows : ∀ {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : GlobalTheory.ChiGrid.Consts}, GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → HostHyp D → GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D → ∀ {F : Face D A}, GlobalTheory.Hk3.Core R F → sc.cGap = 1 → ∀ {G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} (W : G'.Weil), W.Over R → ∀ G : GlobalTheory.Grid.GridPre R, G.IsSpaces → G.IsChars → SpAgree G W → (∀ i, i < D.R.m → ∀ κ : G'.CosAt i, IsThetaAt W.ψ (symplO _ _) (heisO W.ψ _ _) G.idem (latO (G'.pS (.chi i 0)) (G'.pT (.chi i 0)) (G'.latS (.chi i 0) : Set _) (G'.latT (.chi i 0) : Set _) fun _ => True) 1 (W.vac i) (cosInd G.idem κ) (W.cosVec i κ)) → ∃ X ωT vacT ItT ωC vacC ItC dn ItU vC, (withArr G X ωT vacT ItT ωC vacC ItC dn ItU vC).IsArrows ∧ (withArr G X ωT vacT ItT ωC vacC ItC dn ItU vC).IsData ∧ ArrAgree (withArr G X ωT vacT ItT ωC vacC ItC dn ItU vC) W := by sorry
