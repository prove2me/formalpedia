-- Prove2me | solution 1 for GlobalTheory.CuspGeo.TrReal.gm_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:25.130899+00:00
-- url     : https://prove2.me/submissions/4682e112-0e5e-4ddf-b246-cc270a91ff09

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ea.hex_32.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogNormEstimates
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Definitions.hex_8a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceFormRealCoordinatesIntegralGram
import Theorems.hex_8d.hex_e6.Thm_GlobalTheory_CuspGeo_TrReal_pair_vec
import Theorems.hex_d6.hex_db.Thm_GlobalTheory_CuspGeo_TrReal_signMat_mulVec
import Theorems.hex_63.hex_19.Thm_GlobalTheory_CuspGeo_TrReal_mul_apply_dot
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.TrReal
variable (I : AutInst)
variable {I} {N : ℕ} (ρ : (InfinitePlace I.F → Fin I.n → ℂ) ≃ₗ[ℝ] (Fin N → ℝ))
namespace GlobalTheory.CuspGeo.TrReal
theorem _root_.solution (hρ : IsRealCoord I ρ) (c : ℕ) (y : I.Ginf) (e : Fin N → Fin I.n → I.E) (i j) :
    ((gm I ρ y e)ᵀ * ((2 * c : ℝ) • signMat ρ) * gm I ρ y e) i j = c * (trForm I (e i) (e j) : ℝ) := by
  rw [mul_apply_dot]
  have h1 : (fun k => gm I ρ y e k i) = ρ (vec I y (e i)) := rfl
  have h2 : (fun k => gm I ρ y e k j) = ρ (vec I y (e j)) := rfl
  rw [h1, h2, smul_mulVec, dotProduct_smul, signMat_mulVec, hρ, ← pair_vec I y (e i) (e j), smul_eq_mul]
  ring
end GlobalTheory.CuspGeo.TrReal
