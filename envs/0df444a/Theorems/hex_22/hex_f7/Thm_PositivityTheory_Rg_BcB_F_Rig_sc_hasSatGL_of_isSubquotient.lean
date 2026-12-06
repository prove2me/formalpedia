-- Prove2me | Theorems.hex_22.hex_f7.Thm_PositivityTheory_Rg_BcB_F_Rig_sc_hasSatGL_of_isSubquotient
-- name    : PositivityTheory.Rg.BcB.F.Rig.sc_hasSatGL_of_isSubquotient
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:21.9897+00:00
-- url     : https://prove2.me/theorems/22f7454c-08e4-5b6e-a51a-aee056bb7e91
-- title:
--   Rig: sc has Sat GL of is Subquotient
-- statement:
--   The Rig construction uses the sc has Sat GL of is Subquotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SatakeRigidity/LSplitConj.lean#L27-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SatakeRigidity/LSplitConj.lean#L27-L54

import Mathlib
import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_StFull
import Definitions.hex_0d.hex_11.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_SphLocProd
import Definitions.hex_51.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_UnramB
import Definitions.hex_7f.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_SplitSph
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedOfSphericalVectorDictionary
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_23.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfIsCompAlongSplit
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_d5.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LSplitConj
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rig
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
omit [IsCMField E]

theorem PositivityTheory.Rg.BcB.F.Rig.sc_hasSatGL_of_isSubquotient {w : HeightOneSpectrum (𝓞 E)} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (hρs : IsSmooth ρ)
    (σ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) W) (hsub : GlobalTheory.SmGL.IsSubquotient σ ρ)
    (hsph : GlobalTheory.LGrp.IsSpherical σ (GlobalTheory.LFun.KGL w n)) (B : Multiset ℂˣ)
    (hsat : ∀ f ∈ fixed ρ (GlobalTheory.LFun.KGL w n), f ≠ 0 → GlobalTheory.LFun.IsSatVecGL w ρ f B) :
    GlobalTheory.LFun.HasSatGL w σ B := by sorry
