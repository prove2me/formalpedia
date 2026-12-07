-- Prove2me | Theorems.hex_14.hex_d0.Thm_GlobalTheory_GalTaylor_toBcris_xiExt
-- name    : GlobalTheory.GalTaylor.toBcris_xiExt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:41.800426+00:00
-- url     : https://prove2.me/theorems/14d024c3-9c1d-5cbb-b154-215d56fae798
-- title:
--   Gal Taylor: to Bcris xi Ext
-- statement:
--   The Gal Taylor construction uses the to Bcris xi Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowGaloisSubOneMemTensorAcrisImage.lean#L111-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowGaloisSubOneMemTensorAcrisImage.lean#L111-L131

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

theorem GlobalTheory.GalTaylor.toBcris_xiExt (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (P : PhiMod O K l e a ι) {W : Vec K a ι}
    (hW : ∀ τ j, W τ j ∈ S O K e) (h : P.xiExt W ∈ P.MMl)
    (hx : ∀ j, P.xi (fun _ => Pi.single j 1) ∈ P.MMl) (k : ι) :
    toBcris t ϖ P ⟨P.xiExt W, h⟩ k =
      ∑ j, toOB l O (ϖ.iC t K fun τ => ⟨W τ j, hW τ j⟩) * toBcris t ϖ P ⟨_, hx j⟩ k := by sorry
