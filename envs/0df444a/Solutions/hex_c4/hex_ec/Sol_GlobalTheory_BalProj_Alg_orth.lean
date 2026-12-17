-- Prove2me | solution 1 for GlobalTheory.BalProj.Alg.orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:03:42.440422+00:00
-- url     : https://prove2.me/submissions/bef7eaec-d5dc-4cbc-beb6-96d65099e53a

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigRank
import Definitions.hex_03.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalancedSymmetricLieTensorsFiniteProjectiveRank
import Theorems.hex_ee.hex_da.Thm_GlobalTheory_BalProj_Alg_eq_zero_of_unit
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.BalProj GlobalTheory.BalProj.Alg
open Module
variable {O R J : Type} [CommRing R] [Fintype J] {n : ℕ} {A : O → Matrix (Fin n) (Fin n) R} {χ : J → O → R}
  {P : J → Matrix (Fin n) (Fin n) R}
namespace GlobalTheory.BalProj.Alg
theorem _root_.solution (hl : ∀ τ a, A a * P τ = χ τ a • P τ) (hr : ∀ τ a, P τ * A a = χ τ a • P τ)
    (hs : ∀ σ τ, σ ≠ τ → ∃ a, IsUnit (χ σ a - χ τ a)) {σ τ : J} (h : σ ≠ τ) : P σ * P τ = 0 := by
  obtain ⟨a, ha⟩ := hs σ τ h
  refine eq_zero_of_unit ha ?_
  rw [← Matrix.smul_mul, ← hr, ← Matrix.mul_smul, ← hl, Matrix.mul_assoc]
end GlobalTheory.BalProj.Alg
