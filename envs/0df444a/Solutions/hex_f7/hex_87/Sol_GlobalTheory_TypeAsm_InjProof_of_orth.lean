-- Prove2me | solution 1 for GlobalTheory.TypeAsm.InjProof.of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:06:33.349432+00:00
-- url     : https://prove2.me/submissions/3d53f719-6f6a-4ce9-992a-a36ad6b52baf

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_62.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqCHolds
import Definitions.hex_c2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProofStatement
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Definitions.hex_de.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDeterminedByFrameClassAndIsometry
import Theorems.hex_0b.hex_24.Thm_GlobalTheory_TypeAsm_InjProof_fixedFrameOfWord_isotropicSpan_eq
import Theorems.hex_4b.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_symm_zero
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_e8.hex_15.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_mem_orth_9c2f6deb91c2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.InjProof
open Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace GlobalTheory.TypeAsm.InjProof
theorem _root_.solution (u : D.what₂.Word) {x : (VS D).V} (h : x ∈ orth (VS D) (Xsp (lf D (X.Fu u)))) :
    ∀ b : Fin D.R.rS, (HV D).B ((F0 X u).e b.castSucc) x = 0 := by
  intro b
  rw [Formalism.MainNotions.BridgeLemma₂.c3eqv_mem_orth] at h
  have hb : (F0 X u).e b.castSucc ∈ Xsp (lf D (X.Fu u)) := by
    rw [← fixedFrameOfWord_isotropicSpan_eq]; exact Submodule.subset_span ⟨b, b.2, rfl⟩
  exact p_symm_zero (VS D) (h _ hb)
end GlobalTheory.TypeAsm.InjProof
