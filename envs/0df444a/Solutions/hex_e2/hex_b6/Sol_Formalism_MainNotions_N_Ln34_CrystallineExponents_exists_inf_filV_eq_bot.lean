-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.exists_inf_filV_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:42:51.820614+00:00
-- url     : https://prove2.me/submissions/2e75a03c-b226-42e9-bfef-8b1f006a9489

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Theorems.hex_bd.hex_cf.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_filVB_anti
import Theorems.hex_da.hex_58.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_filV_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution (D : Submodule LL (V ⊗[Qp] BdR)) [FiniteDimensional LL D] :
    ∃ a : ℤ, D ⊓ FilV PD (LL := LL) (V := V) a = ⊥ := by
  have hex : ∃ n : ℕ, ∃ a : ℤ, finrank LL ↥(D ⊓ Formalism.WeaklyAdmissibleFiltrations.FilV PD (LL := LL) (V := V) a) = n :=
    ⟨_, 0, rfl⟩
  obtain ⟨a, ha⟩ := Nat.find_spec hex
  refine ⟨a, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  refine filV_sep PD (LL := LL) x fun b => ?_
  rcases le_total b a with hba | hab
  · exact filVB_anti PD hba (Submodule.mem_inf.mp hx).2
  · have hle : D ⊓ Formalism.WeaklyAdmissibleFiltrations.FilV PD (LL := LL) (V := V) b ≤ D ⊓ Formalism.WeaklyAdmissibleFiltrations.FilV PD (LL := LL) (V := V) a :=
      inf_le_inf_left D (filVB_anti PD hab)
    have hfin : FiniteDimensional LL ↥(D ⊓ Formalism.WeaklyAdmissibleFiltrations.FilV PD (LL := LL) (V := V) a) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have heq : D ⊓ Formalism.WeaklyAdmissibleFiltrations.FilV PD (LL := LL) (V := V) b = D ⊓ Formalism.WeaklyAdmissibleFiltrations.FilV PD (LL := LL) (V := V) a :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [ha]; exact Nat.find_min' hex ⟨b, rfl⟩)
    rw [← heq] at hx
    exact (Submodule.mem_inf.mp hx).2
end Formalism.MainNotions.N.Ln34.CrystallineExponents
