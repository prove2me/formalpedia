-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.QORTX.rhoL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T11:16:20.558297+00:00
-- url     : https://prove2.me/submissions/4a7cea0f-ef86-472c-b727-6d7886794204

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_27.hex_75.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_KFiniteCuspForms_CuspSp
import Definitions.hex_fc.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemL2OfBoundedContinuousInvariant
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGLLocalComponentsEventuallySatake
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyMemFixed
import Definitions.hex_3b.hex_08.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SameSatakeOfProjection
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open scoped InnerProductSpace
open PositivityTheory.jumpWindows
open PositivityTheory PositivityTheory.AdelicQuotientData PositivityTheory.AdelicQuotientData.QORTX
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace PositivityTheory.AdelicQuotientData.QORTX
theorem _root_.solution (w : Pl E) (g : GL (Fin a) (w.adicCompletion E)) (v : L2 (latticeGL E a) μ) :
    rhoL μ w g v = R (latticeGL E a) μ (finGL E a (locGL E a w g)) v := rfl
end PositivityTheory.AdelicQuotientData.QORTX
