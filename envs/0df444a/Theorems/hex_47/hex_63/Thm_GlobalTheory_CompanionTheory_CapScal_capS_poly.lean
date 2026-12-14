-- Prove2me | Theorems.hex_47.hex_63.Thm_GlobalTheory_CompanionTheory_CapScal_capS_poly
-- name    : GlobalTheory.CompanionTheory.CapScal.capS_poly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:47:25.981079+00:00
-- url     : https://prove2.me/theorems/4763bd7e-1a27-5c95-a4a8-438d3cc5058a
-- title:
--   Cap Scal: cap S poly
-- statement:
--   The Cap Scal construction uses the cap S poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L511-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L511-L524

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_61.hex_ea.Thm_GlobalTheory_FiltrationEquivalenceRelation_blk
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_b2.hex_c0.Thm_GlobalTheory_LieONB_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapScal
open Polynomial
variable {H : Type} [AddCommGroup H] [Module ℂ H] {n : ℕ}

theorem GlobalTheory.CompanionTheory.CapScal.capS_poly {R : Type} [CommRing R] [Nontrivial R] [Algebra ℂ R] (ι : R →ₐ[ℂ] Module.End ℂ H)
    (F : Fin n → Fin n → Module.End ℂ H) (lev : Fin n → ℕ) (hmem : ∀ j u, capS F lev j u ∈ ι.range) (σ : ℕ → ℂ)
    (j : ℕ) (hj : j ∈ univ.image lev) :
    ∃ p : R[X], p.Monic ∧ p.natDegree = (blk lev j).card ∧
      (∀ u : ℂ, ι (p.eval (algebraMap ℂ R u)) = capS F lev j (u - σ j)) ∧
      ι (p.coeff ((blk lev j).card - 1)) = ∑ a ∈ blk lev j, F a a - (((blk lev j).card : ℂ) * σ j) • (1 : Module.End ℂ H) := by sorry
