-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.Wt_Lop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:32:59.888231+00:00
-- url     : https://prove2.me/submissions/c3f57204-6e5a-4ab1-9ac1-a1a395d81d72

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_ef.hex_d3.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_isSm_d__322bde858a82
import Theorems.hex_50.hex_61.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_smul
import Theorems.hex_90.hex_69.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_sub
import Theorems.hex_2f.hex_c5.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lS_569c5c17161c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
variable (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {β : ℂ} (hψ : HasDerivAt ψ β 0)
  (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
include hl hψ hW
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {k : ℤ} {u : H} (hu : IsSm σ u) (hk : u ∈ weightSpace σ k) (t : ℝ) :
    Wt σ l (Lop σ u) t = Wt σ l (dπ σ lH u) t - (bT β t + k) * Wt σ l u t := by
  rw [Lop, Wt_sub (isSm_dπ σ hu lH) ((hGL2.smoothVectors (πσ σ)).smul_mem _ (isSm_dπ σ hu lS)),
    Wt_smul (isSm_dπ σ hu lS), Wt_dπ_lS hl hψ hW hu hk, bT]
  ring_nf
  rw [Complex.I_sq]
  ring
end GroundTheory.Automorphic.ArchWhittaker
