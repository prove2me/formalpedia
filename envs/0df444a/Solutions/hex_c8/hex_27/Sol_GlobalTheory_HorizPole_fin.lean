-- Prove2me | solution 1 for GlobalTheory.HorizPole.fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:40.285341+00:00
-- url     : https://prove2.me/submissions/9269faff-f6f1-4d26-887f-88a3de624ee3

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_bc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIffStatement
import Definitions.hex_99.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HorizontalModBreuilKisinOfEulerNoPole
import Theorems.hex_82.hex_fc.Thm_GlobalTheory_HorizPole_one_div_lt
import Theorems.hex_12.hex_d8.Thm_GlobalTheory_BK_BKDat_smul_mem_Mext
import Theorems.hex_57.hex_07.Thm_GlobalTheory_BK_PhiMod_mem_Man
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_9b.hex_48.Thm_GlobalTheory_T_breuilKisin_xiExt_mem_rigidTensor_iff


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
noncomputable section
open GlobalTheory GlobalTheory.HorizPole
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
  [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
namespace GlobalTheory.HorizPole
theorem _root_.solution (D : BKDat O K l e a ι η H) (r : Vec K a ι) (hr : ∀ τ i, r τ i ∈ Rpi O K l e) :
    E K l e ^ η • D.xiExt r ∈ D.Man :=
  D.mem_Man.2 (D.smul_mem_Mext (A_le_Rpi l e)
    ((GlobalTheory.T.breuilKisin_xiExt_mem_rigidTensor_iff O K l e a ι D.toPhiMod (1 / e) one_div_lt r).2 (mem_tot.2 fun τ i => hr τ i)))
end GlobalTheory.HorizPole
