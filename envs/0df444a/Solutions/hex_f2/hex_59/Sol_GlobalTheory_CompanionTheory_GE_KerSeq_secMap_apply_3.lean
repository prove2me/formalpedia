-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.GE.KerSeq.secMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:23:02.86478+00:00
-- url     : https://prove2.me/submissions/cf62408b-e43f-4ede-8b2f-bf0f7d1d26be

import Mathlib
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_4b.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsSpanEventually
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.KerSeq
variable {X : Scheme.{0}}
theorem solution {F G : X.Modules} (φ : F ⟶ G) (U : X.Opens) (x : Γ(F, U)) :
    secMap φ U x = φ.app U x := by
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
  | (try unfold secMap; try unfold app; first | rfl | simp_all | ring | omega | grind | aesop)
