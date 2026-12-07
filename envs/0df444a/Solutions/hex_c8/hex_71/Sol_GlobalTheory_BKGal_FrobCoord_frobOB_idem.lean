-- Prove2me | solution 1 for GlobalTheory.BKGal.FrobCoord.frobOB_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:18.551114+00:00
-- url     : https://prove2.me/submissions/198d85a5-4f49-4ce7-b771-1ae7dbb29951

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToBcrisPhi
import Theorems.hex_86.hex_8b.Thm_GlobalTheory_BKReal_frobOA_idem
import Theorems.hex_34.hex_1d.Thm_GlobalTheory_BKReal_frobOB_toOB
import Theorems.hex_ca.hex_80.Thm_GlobalTheory_BKReal_frobOCr_toOCr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.FrobCoord
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
namespace GlobalTheory.BKGal.FrobCoord
theorem _root_.solution (t : Wq l a →ₐ[ℤ_[l]] O) (τ : ZMod a) :
    frobOB l O (idem (constB t) τ) = idem (constB t) (τ + 1) := by
  change frobOB l O (toOB l O (toOCr l O (idem (constA t) τ))) = toOB l O (toOCr l O (idem (constA t) (τ + 1)))
  rw [frobOB_toOB, frobOCr_toOCr, frobOA_idem]
end GlobalTheory.BKGal.FrobCoord
