-- Prove2me | solution 1 for GlobalTheory.T.weight_filtration_strand_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:56:59.139132+00:00
-- url     : https://prove2.me/submissions/13fac319-efea-41ee-b470-fbcab767ecab

import Mathlib
import Definitions.hex_c7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightFiltrationStrandDecomposition
import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_16.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightFiltrationStrandDecompositionStatement
import Theorems.hex_b2.hex_8b.Thm_GlobalTheory_WeilDeligne_PrimDecomp_SubStab_strand_and_lowPart_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a : WDRep h V) (m : ℕ), (∀ (k : ℤ) (σ : Weil h), ∀ v ∈ wtSpace a k, a.ρ σ v ∈ wtSpace a k) → (∀ (k : ℤ), ∀ v ∈ wtSpace a k, a.N v ∈ wtSpace a (k + 2)) → (∀ k : ℤ, (m : ℤ) < k → wtSpace a k = ⊥) → IsSubWD a (strand a.N (wtSpace a (-(m : ℤ))) m) ∧ IsSubWD a (lowPart (wtSpace a) a.N m) := by
  first | exact @GlobalTheory.WeilDeligne.PrimDecomp.SubStab.strand_and_lowPart_stable | exact GlobalTheory.WeilDeligne.PrimDecomp.SubStab.strand_and_lowPart_stable | (intros; apply GlobalTheory.WeilDeligne.PrimDecomp.SubStab.strand_and_lowPart_stable <;> assumption)
end _root_.GlobalTheory.T
