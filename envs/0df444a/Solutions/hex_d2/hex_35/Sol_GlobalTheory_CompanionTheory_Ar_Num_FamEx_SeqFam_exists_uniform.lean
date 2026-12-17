-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam.exists_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:40:53.207202+00:00
-- url     : https://prove2.me/submissions/8d259781-c8f6-40f2-8b14-3bf80ad00911

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_3e.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeBoundStatement
import Definitions.hex_4b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPairingTorsionFreeStatement
import Definitions.hex_2c.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeBoundStatement
import Definitions.hex_4f.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeFinalStatement
import Definitions.hex_d7.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeHeight
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam
theorem _root_.solution {Ix : Type} [Fintype Ix] (Rt : Subalgebra o Ω) {f : Ω} (hf : f ∈ Rt) (z : Ix → Ω)
    (h : ∀ j, ∃ m : ℕ, f ^ m * z j ∈ Rt) : ∃ m : ℕ, ∀ j, f ^ m * z j ∈ Rt := by
  classical
  choose m hm using h
  refine ⟨∑ j, m j, fun j => ?_⟩
  have hle : m j ≤ ∑ j, m j := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, add_comm, pow_add, _root_.mul_assoc]
  exact Rt.mul_mem (Rt.pow_mem hf k) (hm j)
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam
