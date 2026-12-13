-- Prove2me | solution 2 for CompanionTheory.jumpWindows.repW_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:59:11.886792+00:00
-- url     : https://prove2.me/submissions/18f4bbc0-e146-41aa-8902-0df3c0a68d0a

import Mathlib
import Definitions.hex_68.hex_8f.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_RapidDecayFamilies_MirabolicColumnBlock
import Definitions.hex_a5.hex_80.Def_P2M_Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_JacquetShalikaBounds_lift_levelP_alt__1bfd2b3b745bef4e
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_b8.hex_d9.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_RapidDecayFamilies_WhittakerVanishingImpliesZero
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
open CompanionTheory CompanionTheory.jumpWindows
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
theorem solution (w : Pl E) (u : GL (Fin a) (w.adicCompletion E)) (φ : XB E a) :
    repW a w u φ = Rt E a (fl a w u) φ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold repW; first | rfl | simp_all | ring | omega | grind | aesop)
