-- Prove2me | Theorems.hex_3b.hex_6a.Thm_PositivityTheory_Rg_BcB_F_Rig_of_eq_of_isSpeh
-- name    : PositivityTheory.Rg.BcB.F.Rig.of_eq_of_isSpeh
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:45:53.795075+00:00
-- url     : https://prove2.me/theorems/3b6a9ce1-8a71-5085-a3b6-df2c83817e7c
-- title:
--   Rig: of eq of is Speh
-- statement:
--   The Rig construction uses the of eq of is Speh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SatakeRigidity/OfEqOfIsSpeh.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SatakeRigidity/OfEqOfIsSpeh.lean#L21-L28

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_ThetaOfCsdR
import Definitions.hex_fb.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_AscSeedHolds2
import Definitions.hex_bb.hex_4c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_AllPlaceRigidityResidual
import Definitions.hex_aa.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetOfStringsDeterminesPointsDegreesStatement
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_e3.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_OfEqOfIsSpeh
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_56.hex_2f.Thm_Formalism_GaloisIrreducibility_irred
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_ea.hex_6b.Thm_GlobalTheory_GrowthComplete_IsCauchy_smooth
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_AbLocusSmooth_smooth
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_83.hex_3c.Thm_GlobalTheory_Osc_smooth
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_be.hex_a0.Thm_PositivityTheory_RgGu_SRC_StageC_Emb_of
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rig
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.F.Rig.of_eq_of_isSpeh {w : HeightOneSpectrum (𝓞 E)} {N N' : ℕ} (σ : SmIrr (GL (Fin N) (w.adicCompletion E)))
    (σ' : SmIrr (GL (Fin N') (w.adicCompletion E))) (x : GlobalTheory.LocGL.IrrGL (w.adicCompletion E)) (d : ℕ)
    (h : GlobalTheory.LocGL.IsSpeh x d σ.ρ) (h' : GlobalTheory.LocGL.IsSpeh x d σ'.ρ) :
    GlobalTheory.LocGL.IrrGL.of σ.ρ σ.smooth σ.irred = GlobalTheory.LocGL.IrrGL.of σ'.ρ σ'.smooth σ'.irred := by sorry
