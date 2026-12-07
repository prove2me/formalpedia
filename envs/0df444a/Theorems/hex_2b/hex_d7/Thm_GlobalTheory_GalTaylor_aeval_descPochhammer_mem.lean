-- Prove2me | Theorems.hex_2b.hex_d7.Thm_GlobalTheory_GalTaylor_aeval_descPochhammer_mem
-- name    : GlobalTheory.GalTaylor.aeval_descPochhammer_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:49.236105+00:00
-- url     : https://prove2.me/theorems/2bd74d69-e31e-5eec-9c1a-f0ca5a8ec771
-- title:
--   Gal Taylor: aeval desc Pochhammer mem
-- statement:
--   The Gal Taylor construction uses the aeval desc Pochhammer mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowGaloisSubOneMemTensorAcrisImage.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowGaloisSubOneMemTensorAcrisImage.lean#L65-L74

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Definitions.hex_f5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowGaloisSubOneMemTensorAcrisImage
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

theorem GlobalTheory.GalTaylor.aeval_descPochhammer_mem {V R : Type} [AddCommGroup V] [Module K V] [CommRing R] [Module R V]
    (W : Submodule R V) (φ : Module.End K V) (hφ : ∀ m ∈ W, φ m ∈ W) (n : ℕ) :
    ∀ m ∈ W, Polynomial.aeval φ (descPochhammer K n) m ∈ W := by sorry
