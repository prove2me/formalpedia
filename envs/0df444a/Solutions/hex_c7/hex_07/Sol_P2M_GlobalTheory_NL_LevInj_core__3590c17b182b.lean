-- Prove2me | solution 1 for P2M_GlobalTheory_NL_LevInj_core__3590c17b182b
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:41:37.212124+00:00
-- url     : https://prove2.me/submissions/3bd3d7de-cb18-41d7-b929-b1c7197a9fa8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Theorems.hex_ad.hex_56.Thm_GlobalTheory_NL_LevInj_coeff_smul_hahn
import Theorems.hex_7f.hex_a8.Thm_GlobalTheory_NL_LevInj_core
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LevInj
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
theorem solution {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (lev : A →+* PowerSeries L) (ex : N →+ (ℤ → M)) (hb : ∀ x, ∃ m : ℤ, ∀ k < m, ex x k = 0)
    (hsm : ∀ a x, ex (a • x) = conv (lev a) (ex x))
    (D : Submodule L M) (hF : Full D (latSpan ex)) (r : ℕ) (hr : r ≤ Module.finrank L D)
    (nb : Module.Basis (Fin r) A N) :
    (∀ e : Fin r → PowerSeries L, ∑ j, conv (e j) (ex (nb j)) = 0 → e = 0) ∧
    (∀ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∃ e : Fin r → PowerSeries L, f = ∑ j, conv (e j) (ex (nb j))) ∧
    ∀ (y : N) (k : ℕ), (∃ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∀ j : ℤ, ex y j = f (j - k)) ↔
      ∀ j, nb.repr y j ∈ (Ideal.span {(PowerSeries.X : PowerSeries L) ^ k}).comap lev := by
  letI : Module (PowerSeries L) (HahnModule ℤ L M) := Module.compHom _ (HahnSeries.ofPowerSeries ℤ L)
  let c : HahnModule ℤ L M →+ (ℤ → M) :=
    AddMonoidHom.mk' (fun y => ((HahnModule.of L).symm y).coeff) (fun _ _ => rfl)
  have hbd : ∀ x, BddBelow (Function.support (ex x)) := fun x => by
    obtain ⟨m, hm⟩ := hb x
    exact ⟨m, fun k hk => not_lt.1 fun h => hk (hm k h)⟩
  exact core c (fun a b h => (HahnModule.of L).symm.injective (HahnSeries.ext h))
    (fun e y => coeff_smul_hahn e y) lev ex
    (fun x => HahnModule.of L (HahnSeries.ofSuppBddBelow (ex x) (hbd x))) (fun _ => rfl) hsm D hF r hr nb
