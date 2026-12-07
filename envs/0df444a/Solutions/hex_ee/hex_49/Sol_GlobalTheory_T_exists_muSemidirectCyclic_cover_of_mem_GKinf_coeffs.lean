-- Prove2me | solution 1 for GlobalTheory.T.exists_muSemidirectCyclic_cover_of_mem_GKinf_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:21:35.687105+00:00
-- url     : https://prove2.me/submissions/26d74106-e971-4885-93d7-9979427a121f

import Mathlib
import Definitions.hex_79.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMuSemidirectCyclicCoverOfMemGKinfCoeffs
import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMuSemidirectCyclicCoverOfMemGKinfCoeffsStatement
import Theorems.hex_96.hex_58.Thm_GlobalTheory_KinfCover_exists_covers_of_mem_GKinf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e), ∀ k ∈ ϖ.GKinf, ∃ γ : TameGal K l e a, Covers K t ϖ k γ := by
  first | exact @GlobalTheory.KinfCover.exists_covers_of_mem_GKinf | exact GlobalTheory.KinfCover.exists_covers_of_mem_GKinf | (intros; apply GlobalTheory.KinfCover.exists_covers_of_mem_GKinf <;> assumption)
end _root_.GlobalTheory.T
