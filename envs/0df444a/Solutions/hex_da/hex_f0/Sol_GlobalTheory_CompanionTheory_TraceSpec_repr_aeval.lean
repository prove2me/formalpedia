-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceSpec.repr_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:32.402348+00:00
-- url     : https://prove2.me/submissions/4a06c35f-b4c5-43eb-b0c9-37a06a9346c2

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)
namespace GlobalTheory.CompanionTheory.TraceSpec
theorem _root_.solution {F S : Type*} [Field F] [CommRing S] [Algebra F S] (pb : PowerBasis F S)
    (r : F[X]) (hr : r.natDegree < pb.dim) (i : Fin pb.dim) :
    pb.basis.repr (aeval pb.gen r) i = r.coeff i := by
  have hrep : ∀ k : Fin pb.dim, pb.basis.repr (pb.gen ^ (k : ℕ)) = Finsupp.single k 1 := by
    intro k
    rw [← pb.basis_eq_pow k]
    exact pb.basis.repr_self k
  rw [aeval_eq_sum_range' hr, map_sum, Finsupp.finset_sum_apply]
  rw [Finset.sum_eq_single (i : ℕ)]
  · rw [map_smul, Finsupp.smul_apply, hrep i]
    simp
  · intro b hb hbi
    rw [map_smul, Finsupp.smul_apply, hrep ⟨b, Finset.mem_range.1 hb⟩]
    have hne : (⟨b, Finset.mem_range.1 hb⟩ : Fin pb.dim) ≠ i := fun h => hbi (congrArg Fin.val h)
    simp [Finsupp.single_apply, hne]
  · intro h
    exact (h (Finset.mem_range.2 i.2)).elim
end GlobalTheory.CompanionTheory.TraceSpec
