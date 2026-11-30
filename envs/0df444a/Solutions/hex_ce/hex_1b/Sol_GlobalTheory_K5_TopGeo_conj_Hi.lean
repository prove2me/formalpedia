-- Prove2me | solution 1 for GlobalTheory.K5.TopGeo.conj_Hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:26:14.769737+00:00
-- url     : https://prove2.me/submissions/fcf13b85-9348-4fdf-9898-74094022bb16

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_45.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTopologicalGeneratorTauTowerStatement
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisDenseTauPowMulFixingQRootsStatement
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKillsStatement
import Definitions.hex_87.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPoStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerIntegerDecompositionByTauStatement
import Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisCoboundaryCongZeroModPrimePowStatement
import Definitions.hex_d3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleTwistedCoboundary
import Theorems.hex_84.hex_cc.Thm_GlobalTheory_K5_TopGeo_fix_zeta
import Theorems.hex_e9.hex_96.Thm_GlobalTheory_K5_TopGeo_mem_Hi
import Theorems.hex_9a.hex_4c.Thm_GlobalTheory_K5_TopGeo_mem_Hi_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TopGeo
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.TopGeo
theorem _root_.solution (T : Tower p Ω) {τ : Gal p Ω} (hτG : τ ∈ Ggeo p Ω)
    (hτq : ∀ n, τ (T.qq n) = T.ζ n * T.qq n) {h : Gal p Ω} (hh : h ∈ Ggeo p Ω ⊓ ⨅ n, Gn T n) :
    τ⁻¹ * h * τ ∈ Ggeo p Ω ⊓ ⨅ n, Gn T n := by
  refine mem_Hi_of (mul_mem (mul_mem (inv_mem hτG) (mem_Hi hh).1) hτG) fun n => ?_
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτq n, map_mul, fix_zeta T n (mem_Hi hh).1,
    (mem_Hi hh).2 n, ← hτq n, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
end GlobalTheory.K5.TopGeo
