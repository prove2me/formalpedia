-- Prove2me | solution 1 for PI.SchurPlaces.LeviLA.U_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:40:38.562599+00:00
-- url     : https://prove2.me/submissions/1d33f0d3-ca15-46b3-816d-aec503f93d3b

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Theorems.hex_b7.hex_60.Thm_PI_SchurPlaces_LeviLA_spanLt_le
import Theorems.hex_8c.hex_00.Thm_PI_SchurPlaces_LeviLA_e_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
namespace PI.SchurPlaces.LeviLA
theorem _root_.solution (hS : InS e z (U : Matrix (Fin n) (Fin n) ℂ)) {x : Fin n → ℂ} (hx : x ∈ Xs e) :
    (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x ∈ Xs e := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, rfl⟩ := hv
    have h1 := spanLt_le e a.1 (hS.1 a)
    have e1 : (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ e a =
        ((U : Matrix (Fin n) (Fin n) ℂ) - 1) *ᵥ e a + e a := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
    rw [e1]
    exact Submodule.add_mem _ h1 (e_mem e a)
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hu
end PI.SchurPlaces.LeviLA
