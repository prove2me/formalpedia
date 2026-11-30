-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.indep_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:20.349966+00:00
-- url     : https://prove2.me/submissions/4a34b6ae-53a5-455b-a48c-cc9648da569e

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Theorems.hex_a5.hex_b2.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_mem_Ub
import Theorems.hex_3f.hex_01.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_count_step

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
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
variable {r : ℕ} {Fil : ℤ → Submodule LL E} (hFa : Antitone Fil) (D : Submodule LL E)
  [FiniteDimensional LL D] {e : Fin r → ℤ → E}
include hFa
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution (a₀ a₁ : ℤ) (h₀ : D ≤ Fil a₀) (h₁ : D ⊓ Fil a₁ = ⊥)
    (he : ∀ m k, e m k ∈ D ⊓ Fil (-k))
    (hS : ∀ k : ℤ, ∀ w ∈ D ⊓ Fil (-k), ∃ c : Fin r → LL,
      (∀ j < k, ∑ m, c m • e m j ∈ Fil (-j + 1)) ∧ ∑ m, c m • e m k - w ∈ Fil (-k + 1))
    (hr : r ≤ finrank LL ↥D) (c : Fin r → LL) (hc : ∀ j, ∑ m, c m • e m j ∈ Fil (-j + 1)) :
    c = 0 := by
  have hstep := count_step hFa D he hS
  have hconst : ∀ n : ℕ, finrank LL ↥(Ub Fil e (1 - a₁ + n)) +
      finrank LL ↥(D ⊓ Fil (-(1 - a₁ + n) + 1)) =
      finrank LL ↥(Ub Fil e (1 - a₁)) + finrank LL ↥(D ⊓ Fil (-(1 - a₁) + 1)) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ n ih =>
      have h := hstep (1 - a₁ + n)
      have e1 : (1 - a₁ + ((n + 1 : ℕ) : ℤ)) = 1 - a₁ + n + 1 := by push_cast; ring
      have e2 : -(1 - a₁ + (n : ℤ) + 1) + 1 = -(1 - a₁ + (n : ℤ)) := by ring
      rw [e1, e2]
      omega
  have hJ := hconst (a₁ - a₀).toNat
  have hfa1 : -(1 - a₁) + 1 = a₁ := by ring
  rw [hfa1, h₁, finrank_bot] at hJ
  have hDle : D ⊓ Fil (-(1 - a₁ + ((a₁ - a₀).toNat : ℤ)) + 1) = D :=
    inf_eq_left.mpr (le_trans h₀ (hFa (by omega)))
  rw [hDle] at hJ
  have hle : finrank LL ↥(Ub Fil e (1 - a₁)) ≤ r :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun LL)
  have h0 : finrank LL ↥(Ub Fil e (1 - a₁ + ((a₁ - a₀).toNat : ℤ))) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h0
  have hcmem : c ∈ Ub Fil e (1 - a₁ + ((a₁ - a₀).toNat : ℤ)) :=
    (mem_Ub Fil e _ c).mpr fun i _ => hc i
  rw [h0, Submodule.mem_bot] at hcmem
  exact hcmem
end Formalism.MainNotions.N.Ln34.CrystallineExponents
