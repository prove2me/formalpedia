-- Prove2me | solution 1 for GlobalTheory.GalTaylor.toBcris_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:21.708776+00:00
-- url     : https://prove2.me/submissions/37ffb444-cde6-4617-afb5-1f12da971cff

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Definitions.hex_f5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowGaloisSubOneMemTensorAcrisImage
import Theorems.hex_5f.hex_9f.Thm_GlobalTheory_BKReal_PiSys_iB_of_mem
import Theorems.hex_bc.hex_d4.Thm_GlobalTheory_BKReal_toBcris_apply
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_BKReal_toCris_apply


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
open GlobalTheory GlobalTheory.GalTaylor
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.GalTaylor
theorem _root_.solution (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (P : PhiMod O K l e a ι) {m : Vec K a ι}
    (h : m ∈ P.MM) (h' : m ∈ P.MMl) (k : ι) :
    toBcris t ϖ P ⟨m, h'⟩ k = toOB l O (toCris t ϖ P ⟨m, h⟩ k) := by
  rw [toBcris_apply, toCris_apply, ← ϖ.iB_of_mem t K]
  rfl
end GlobalTheory.GalTaylor
