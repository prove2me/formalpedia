-- Prove2me | Theorems.hex_01.hex_7c.Thm_GlobalTheory_BKReal_OfCrystal_exists_ident_of_basis
-- name    : GlobalTheory.BKReal.OfCrystal.exists_ident_of_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:15:44.050764+00:00
-- url     : https://prove2.me/theorems/017cc97b-6035-5c7b-b023-459050263cf0
-- title:
--   Of Crystal: exists ident of basis
-- statement:
--   The Of Crystal construction uses the exists ident of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L480-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L480-L540

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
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

theorem GlobalTheory.BKReal.OfCrystal.exists_ident_of_basis {G : Type} [Group G] [TopologicalSpace G] (T : LocLat G ℚ_[l] K O) {M : Type}
    [AddCommGroup M] [Module (Wq l a)⟦X⟧ M] {q : ℕ} (β : Module.Basis (Fin q) (Wq l a)⟦X⟧ M) :
    letI := zlLat T
    ∀ (J₀ : M →+ WCb l ⊗[ℤ_[l]] ↥T.L.T) (c₀ : Module.Basis (Fin q) (WCb l) (WCb l ⊗[ℤ_[l]] ↥T.L.T)),
      (∀ (s : (Wq l a)⟦X⟧) x, J₀ (s • x) = inclW l (ϖ.ev a s) • J₀ x) → (∀ i, c₀ i = J₀ (β i)) →
      (∀ x, ∃ (k : ℕ) (m : M), inclW l (ϖ.ev a (eis l a e)) ^ k •
        TensorProduct.map (frobW l).toLinearMap LinearMap.id (J₀ x) = J₀ m) →
      (∀ x, ∃ (k : ℕ) (s : Fin q → (Wq l a)⟦X⟧), inclW l (ϖ.ev a (eis l a e)) ^ k • J₀ x =
        ∑ i, inclW l (ϖ.ev a (s i)) • TensorProduct.map (frobW l).toLinearMap LinearMap.id (c₀ i)) →
      (∀ o x, ∃ y, J₀ y = (mulZ T o).lTensor (WCb l) (J₀ x)) →
      ∃ (n : ℕ) (P : PhiMod O K l e a (Fin n)) (I : Ident t ϖ P T), ∀ y, (∃ x, y = kappa T (J₀ x)) ↔
        ∃ (m : Vec K a (Fin n)) (hm : m ∈ P.M), y = I.j (toW t ϖ P ⟨m, mem_ME_of_mem_M hm⟩) := by sorry
