-- Prove2me | Theorems.hex_17.hex_c6.Thm_GlobalTheory_BKReal_OfCrystal_exists_basis
-- name    : GlobalTheory.BKReal.OfCrystal.exists_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:15:43.147288+00:00
-- url     : https://prove2.me/theorems/17c671e1-e322-59c4-a025-701f8bff18e8
-- title:
--   Of Crystal: exists basis
-- statement:
--   The Of Crystal construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L328-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L328-L431

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Theorems.hex_c2.hex_8c.Thm_GlobalTheory_Prism_LocalValue_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per PowerSeries
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.OfCrystal
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O : Type} (K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
variable {K}

theorem GlobalTheory.BKReal.OfCrystal.exists_basis {V : Type} [AddCommGroup V] [Module (OW l O) V] [Module (WCb l) V]
    (hW : ∀ (w : WCb l) (x : V), w • x = ((1 : O) ⊗ₜ[ℤ_[l]] w) • x) {n q : ℕ}
    (v : Module.Basis (Fin n) (OW l O) V) (c : Module.Basis (Fin q) (WCb l) V) (N : AddSubgroup V)
    (hN : ∀ x, x ∈ N ↔ ∃ s : Fin q → (Wq l a)⟦X⟧, x = ∑ i, inclW l (ϖ.ev a (s i)) • c i)
    (hs : ∀ f, ∀ x ∈ N, iR K t ϖ f • x ∈ N) :
    ∃ b : Module.Basis (Fin n) (OW l O) V, (∀ j, b j ∈ N) ∧
      ∀ x ∈ N, ∀ j, ∃ f, b.repr x j = iR K t ϖ f := by sorry
