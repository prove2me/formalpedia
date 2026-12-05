-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_GE_UV_kerOps_comp_ker__ec6c7468fb62
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:50:41.256802+00:00
-- url     : https://prove2.me/submissions/150bf296-cec7-4110-af4b-ef6136d8d93f

import Mathlib
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_4b.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsSpanEventually
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_25.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsEventuallyGenerate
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.UV
variable {X : Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules} {T : Fin (k + 1) → ∀ e, M e ⟶ M (e + 1)}
theorem solution (hc : ∀ i j e, T i e ≫ T j (e + 1) = T j e ≫ T i (e + 1)) (i : Fin k)
    (e : ℕ) : kerOps hc i e ≫ kerι M T (e + 1) = kerι M T e ≫ T i.castSucc e := by
  simp [kerOps, kerι, kerSeq, kernel.map]
