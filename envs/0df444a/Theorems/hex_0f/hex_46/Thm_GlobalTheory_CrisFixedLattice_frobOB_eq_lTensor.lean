-- Prove2me | Theorems.hex_0f.hex_46.Thm_GlobalTheory_CrisFixedLattice_frobOB_eq_lTensor
-- name    : GlobalTheory.CrisFixedLattice.frobOB_eq_lTensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:16:31.509098+00:00
-- url     : https://prove2.me/theorems/0f4624ba-bd73-56a3-a319-738219d37c30
-- title:
--   Cris Fixed Lattice: frob OB eq l Tensor
-- statement:
--   The Cris Fixed Lattice construction uses the frob OB eq l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowSmulEqTmulOfFrobeniusFixedFilZero.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowSmulEqTmulOfFrobeniusFixedFilZero.lean#L87-L92

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_81.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowSmulEqTmulOfFrobeniusFixedFilZero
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
open GlobalTheory GlobalTheory.CrisFixedLattice

theorem GlobalTheory.CrisFixedLattice.frobOB_eq_lTensor {l : ℕ} [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O]
    (x : OB l O) : frobOB l O x = (frobB l).toLinearMap.lTensor O x := by sorry
