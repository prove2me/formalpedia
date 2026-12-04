-- Prove2me | solution 1 for Formalism.L2.Forms.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:19:18.697499+00:00
-- url     : https://prove2.me/submissions/8efa69d3-9e28-4213-85e2-d62a6f18f350

import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Definitions.hex_76.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRep
import Theorems.hex_05.hex_9e.Thm_Formalism_L2_Forms_blkRow_mem
import Theorems.hex_d2.hex_06.Thm_Formalism_L2_Forms_fnOf_change
import Theorems.hex_d7.hex_90.Thm_Formalism_L2_Forms_fnOf_tr
import Theorems.hex_c8.hex_53.Thm_Formalism_L2_Col_fnOf_tr
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions MvPolynomial
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Forms
theorem _root_.solution (lam : ι → DomWeight n) (G : ι → Matrix (Fin n) (Fin n) ℂ) (s : ι → ℤ) (M M' : ι → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ τ, IsUnit (M τ).det) (hM' : ∀ τ, IsUnit (M' τ).det) (P0 : MvPolynomial (ι × Fin n × Fin n) ℂ) (hP0 : P0 ∈ CSpan lam)
    (χ : ℂ) : ∃ P ∈ CSpan lam, ∀ y : Frames G, χ * fnOf G s 1 P0 (y.tr M' hM') = fnOf G s M P y := by
  refine ⟨χ • ((∏ τ, (M' τ * (M τ)⁻¹).det ^ s τ) • blkRow (fun τ => M' τ * (M τ)⁻¹) P0),
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (blkRow_mem _ _ hP0)), fun y => ?_⟩
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← fnOf_change G s M M' hM, fnOf_tr]
end Formalism.L2.Forms
