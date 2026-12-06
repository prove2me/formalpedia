-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatAe.secondCountable_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:25:17.450306+00:00
-- url     : https://prove2.me/submissions/0dfe789a-78cd-4e86-b444-8fbd482881a5

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyMemFixed
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_f4.hex_7c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCT
import Definitions.hex_15.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestTail
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
import Theorems.hex_30.hex_55.Thm_Formalism_L2_Fam_ThC_sc_Af
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.LFun.SatCompare GlobalTheory.LocGL GlobalTheory.WeylGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatAe
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.SatAe
theorem _root_.solution : SecondCountableTopology (GL (Fin a) (Af E)) := by
  haveI := Formalism.L2.Fam.ThC.sc_Af E
  haveI : SecondCountableTopology (Matrix (Fin a) (Fin a) (Af E)) :=
    inferInstanceAs (SecondCountableTopology (Fin a → Fin a → Af E))
  haveI : SecondCountableTopology (Matrix (Fin a) (Fin a) (Af E))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
end GlobalTheory.CompanionTheory.SatAe
