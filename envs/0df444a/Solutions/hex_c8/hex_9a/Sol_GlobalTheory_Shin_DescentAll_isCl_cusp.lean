-- Prove2me | solution 1 for GlobalTheory.Shin.DescentAll.isCl_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:32:05.077667+00:00
-- url     : https://prove2.me/submissions/fe66912d-8661-47e1-8c3d-b35bbaf088e8

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacterHarishChandraProductCuspidalGLOfRegulStatement
import Definitions.hex_3c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLListPropertiesStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnitStatement
import Definitions.hex_70.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraIsotypicPartStatement
import Definitions.hex_02.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInCharacterIsotypicPartSelfStatement
import Definitions.hex_28.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftHarishChandraInductionEqTwistedStatement
import Definitions.hex_a1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftKillsCuspDivisibleDegree
import Definitions.hex_0f.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftKillsCuspOfDegreeNotDvd
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAllPreservesDegreeAndRegularity
import Definitions.hex_ec.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGermBaseChange
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c4.hex_01.Thm_GlobalTheory_T_twistedHarishChandraInductionGL_isTwistedClassFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.DescentAll
namespace GlobalTheory.Shin.DescentAll
theorem _root_.solution (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ) (m k : ℕ) :
    IsCl (cusp θ m k) := by
  intro x y
  have h := ((GlobalTheory.T.twistedHarishChandraInductionGL_isTwistedClassFunction F (RingHom.id F) 0 0 m (fun _ => 1) (fun _ => 1)).2.2 (rootSum θ k)).1 x y
  simp only [cusp]
  rw [h]
end GlobalTheory.Shin.DescentAll
