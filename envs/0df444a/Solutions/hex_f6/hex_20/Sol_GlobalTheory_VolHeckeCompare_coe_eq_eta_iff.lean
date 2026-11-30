-- Prove2me | solution 1 for GlobalTheory.VolHeckeCompare.coe_eq_eta_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:31:27.599592+00:00
-- url     : https://prove2.me/submissions/c4834428-d100-41ba-acbb-d11f3eae3a16

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnitaryVolumePairs
import Definitions.hex_42.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroupStatement
import Definitions.hex_26.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariantStatement
import Definitions.hex_e6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletionStatement
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FinrankAddTwoMulOfHyperbolicPairsStatement
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebraStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOneStatement
import Definitions.hex_02.hex_51.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIdeleNotMulNormStatement
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsInfEmbUnique
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Theorems.hex_78.hex_79.Thm_GlobalTheory_VolHeckeCompare_isEta_iff_normGroup
import Theorems.hex_3e.hex_8d.Thm_GlobalTheory_VolHeckeCompare_circle_eq_neg_one
import Theorems.hex_b3.hex_36.Thm_GlobalTheory_VolHeckeCompare_eta_of_mem
import Theorems.hex_f1.hex_07.Thm_GlobalTheory_VolHeckeCompare_eta_of_not_mem
import Theorems.hex_64.hex_d7.Thm_GlobalTheory_VolHeckeCompare_IsEta_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.VolHeckeCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolHeckeCompare
theorem _root_.solution {D : D7} {η : (AF D.host.F)ˣ →* Circle} (h : IsEta D η) :
    (∀ a, (η a : ℂ) = UnitaryVolumePairs.eta D a) ↔ η.ker = UnitaryVolumePairs.normGroup D := by
  constructor
  · intro e
    refine le_antisymm (fun a ha => ?_) ((isEta_iff_normGroup D η).1 h).1
    by_contra hn
    have h1 := e a
    rw [eta_of_not_mem hn, show η a = 1 from ha] at h1
    norm_num at h1
  · intro e a
    by_cases ha : a ∈ UnitaryVolumePairs.normGroup D
    · rw [eta_of_mem ha, show η a = 1 from ((isEta_iff_normGroup D η).1 h).1 ha]; rfl
    · rw [eta_of_not_mem ha]
      exact circle_eq_neg_one (IsEta_mul_self h a) fun e1 => ha (e ▸ e1)
end GlobalTheory.VolHeckeCompare
