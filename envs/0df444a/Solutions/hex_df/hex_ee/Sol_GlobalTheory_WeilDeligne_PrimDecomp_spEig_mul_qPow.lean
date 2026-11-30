-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.PrimDecomp.spEig_mul_qPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:23:41.841128+00:00
-- url     : https://prove2.me/submissions/6103258d-3694-433e-a3aa-8f0a3a12e019

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
import Definitions.hex_95.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedTopWeightStrand
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_8b.hex_bc.Thm_GlobalTheory_WeilDeligne_qPow_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
noncomputable section
open TensorProduct Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GlobalTheory.WeilDeligne.PrimDecomp
theorem _root_.solution (m : ℕ) (j : Fin (m + 1)) :
    (WDRep.spEig w (m + 1) j : ℂ) * (qPow w ((m : ℝ) / 2) : ℂ) = ((normV w : ℕ) : ℂ) ^ (j : ℕ) := by
  rw [WDRep.spEig, ← Units.val_mul, ← qPow_add,
    show (((j : ℕ) : ℝ) - (((m + 1 : ℕ) : ℝ) - 1) / 2 + (m : ℝ) / 2) = ((j : ℕ) : ℝ) by
      push_cast; ring, coe_qPow, Complex.ofReal_natCast, Complex.cpow_natCast]
end GlobalTheory.WeilDeligne.PrimDecomp
