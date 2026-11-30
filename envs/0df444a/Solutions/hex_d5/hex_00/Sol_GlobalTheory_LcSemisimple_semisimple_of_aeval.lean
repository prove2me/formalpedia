-- Prove2me | solution 1 for GlobalTheory.LcSemisimple.semisimple_of_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:29:01.860076+00:00
-- url     : https://prove2.me/submissions/7c7335a8-2f48-4553-bd06-78eec99e0482

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGradedStatement
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAddStatement
import Definitions.hex_42.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConnectionSemisimpleEigenvalues
import Theorems.hex_e2.hex_1c.Thm_GlobalTheory_LcSemisimple_ker_aeval_prod
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.LcSemisimple
namespace GlobalTheory.LcSemisimple
theorem _root_.solution {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (s : Finset ℤ) (v : ℤ → K) (hv : Function.Injective v)
    (h : Polynomial.aeval f (∏ n ∈ s, (Polynomial.X - Polynomial.C (v n))) = 0) :
    f.IsSemisimple ∧ (∀ μ, f.HasEigenvalue μ → ∃ n ∈ s, μ = v n) ∧
      ⨆ n ∈ s, f.eigenspace (v n) = ⊤ := by
  refine ⟨Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((Polynomial.separable_prod_X_sub_C_iff'.2 hv.injOn).squarefree) h, fun μ hμ => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have h1 := Module.End.aeval_apply_of_hasEigenvector (p := ∏ n ∈ s, (Polynomial.X - Polynomial.C (v n))) hx
    rw [h, LinearMap.zero_apply, eq_comm, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨n, hn, h2⟩ := h1
      exact ⟨n, hn, by simpa [sub_eq_zero] using h2⟩
    · exact absurd h1 hx.2
  · rw [← ker_aeval_prod f v hv s, h, LinearMap.ker_zero]
end GlobalTheory.LcSemisimple
