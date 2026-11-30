-- Prove2me | solution 1 for ModelDimension.algebraic_approximation_valued
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:03:37.854388+00:00
-- url     : https://prove2.me/submissions/283fdb29-d32e-408f-be0c-bc4e74f50256

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_dd.hex_71.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsRootAdicComplete
import Definitions.hex_fd.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_IsAlgebraicStd
import Definitions.hex_57.hex_0a.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AlgebraicApproximationValued
import Theorems.hex_0d.hex_e6.Thm_ModelDimension_Alg_approx_dvr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Pj
open Polynomial IsDedekindDomain
namespace ModelDimension
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (R : Type) [CommRing R] [IsDomain R] [Algebra F R] [Algebra.Smooth F R] (T : CDVR), T.FinRes → ∀ (io : F →+* T.Fr) (ψ : R →+* T.Fr), ψ.comp (algebraMap F R) = io → ∀ (S : Finset R) (n : ℕ) (g : R), g ≠ 0 → ∃ ψ' : R →+* T.Fr, ψ'.comp (algebraMap F R) = io ∧ (∀ x, IsAlgebraic ℤ (ψ' x)) ∧ (∀ s ∈ S, ψ' s = ψ s ∨ (n : ℤ) ≤ vV T.V (ψ' s - ψ s)) ∧ ψ' g ≠ 0 := by
  intro F _ _ R _ _ _ _ T hT io ψ hψ S n g hg
  letI := T.cr; letI := T.dom; letI := T.dvr; letI := T.cpl; letI := T.ch0
  obtain ⟨ψ', h1, h2, h3, h4⟩ :=
    ModelDimension.Alg.approx_dvr F R T.V (FractionRing T.V) hT io ψ hψ S n g hg
  refine ⟨ψ', h1, fun x => ?_, h3, h4⟩
  obtain ⟨p, hp, hpx⟩ := h2 x
  refine ⟨p, hp, ?_⟩
  simp only [Polynomial.aeval_def, algebraMap_int_eq] at hpx
  rw [Polynomial.aeval_def, show algebraMap ℤ T.Fr = Int.castRingHom T.Fr from RingHom.ext_int _ _]
  exact hpx
end ModelDimension
