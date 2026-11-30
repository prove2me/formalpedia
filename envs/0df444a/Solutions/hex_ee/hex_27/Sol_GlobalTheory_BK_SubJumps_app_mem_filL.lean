-- Prove2me | solution 1 for GlobalTheory.BK.SubJumps.app_mem_filL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:11:54.497789+00:00
-- url     : https://prove2.me/submissions/e958be90-06fc-448a-9d61-9ba5abaaeef7

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
import Theorems.hex_98.hex_e1.Thm_GlobalTheory_BK_SubJumps_app_mem_shiftE
import Theorems.hex_3a.hex_b9.Thm_GlobalTheory_BK_Hom_app_mem_Mext
import Theorems.hex_9c.hex_23.Thm_GlobalTheory_BK_Hom_app_mem_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SubJumps
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {η H : ℕ}
namespace GlobalTheory.BK.SubJumps
theorem _root_.solution {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} (F : Hom P Q) (k : ℤ)
    {v : Vec K a ι} (hv : v ∈ P.filL k) : F.app v ∈ Q.filL k := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (Submodule.mem_inf.2
      ⟨F.app_mem_ext (le_away _ _) hy.1,
        app_mem_shiftE F (fun v hv => F.app_mem_Mext (le_away _ _) hv) k hy.2⟩))
    (Submodule.mem_sup_right (app_mem_shiftE F (fun v hv => F.app_mem_ext (le_away _ _) hv) 1 hz))
end GlobalTheory.BK.SubJumps
