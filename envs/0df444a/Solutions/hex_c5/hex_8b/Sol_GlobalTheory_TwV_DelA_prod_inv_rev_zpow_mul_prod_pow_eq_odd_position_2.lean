-- Prove2me | solution 2 for GlobalTheory.TwV.DelA.prod_inv_rev_zpow_mul_prod_pow_eq_odd_position
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:34:43.762652+00:00
-- url     : https://prove2.me/submissions/758a4d17-5ca5-496c-8f23-dacac0a9555a

import Mathlib
import Definitions.hex_3a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SgRevNeZero
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OddTwistedFrameDetFunctionMulUpperTriangular
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
theorem _root_.solution {n : ℕ} (b : Fin n → ℂ) (hb : ∀ r, b r ≠ 0) (c : ℤ) (ν : Fin n → ℕ) (h : ∀ r, (ν r : ℤ) ≤ c) :
    (∏ r, (b (Fin.rev r))⁻¹) ^ (-c) * ∏ r, (b (Fin.rev r))⁻¹ ^ ν r = ∏ r, b r ^ (c - (ν (Fin.rev r) : ℤ)).toNat := by
  have e1 : ∏ r, b (Fin.rev r) ^ (c - (ν r : ℤ)) = ∏ r, b r ^ (c - (ν (Fin.rev r) : ℤ)).toNat :=
    Fintype.prod_equiv Fin.revPerm _ _ (fun r => by
      simp only [Fin.revPerm_apply, Fin.rev_rev]
      rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [h r])])
  rw [← e1, Finset.prod_inv_distrib, inv_zpow', neg_neg, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (hb _), sub_eq_add_neg]
