-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.kk_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:47.449394+00:00
-- url     : https://prove2.me/submissions/6b4bc732-178b-4a70-a525-24e16e6f184a

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_2f.hex_08.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_kt_mul_center
import Theorems.hex_49.hex_e9.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_kt_mul_H

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (hB : B1b) (k : I → ℕ) (a : ι → Gf) (hH : D.Hyp k a) (g : GL (Fin 2) F) (x : Gf) (z : D.Xs) :
    D.kk k a (g : PG F) (((x : Gf ⧸ D.H) : D.Om), z) = D.kt k a g z x := by
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center (GL (Fin 2) F)) g
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul D.H x
  unfold Dat.kk Dat.rep
  dsimp only
  rw [hc, hh, kt_mul_center D hB k a hH.compat g c c.2 z (x * h), kt_mul_H D k a hH.good g z x h]
end UpperTheory.Esk.KernelTermsInvariantLemmas
