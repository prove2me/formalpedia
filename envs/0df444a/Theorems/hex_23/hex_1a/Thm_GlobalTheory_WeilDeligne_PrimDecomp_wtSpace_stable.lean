-- Prove2me | Theorems.hex_23.hex_1a.Thm_GlobalTheory_WeilDeligne_PrimDecomp_wtSpace_stable
-- name    : GlobalTheory.WeilDeligne.PrimDecomp.wtSpace_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:51:28.094128+00:00
-- url     : https://prove2.me/theorems/231a7581-547a-5ada-85f1-81fc4d02227b
-- title:
--   Prim Decomp: wt Space stable
-- statement:
--   The Prim Decomp construction uses the wt Space stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneWeightSpaceStable.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneWeightSpaceStable.lean#L9-L37

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_b9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceLeEigenspacePow
import Definitions.hex_d9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneWeightSpaceStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp

theorem GlobalTheory.WeilDeligne.PrimDecomp.wtSpace_stable : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a : WDRep h V), (∀ (k : ℤ) (σ : Weil h), ∀ v ∈ wtSpace a k, a.ρ σ v ∈ wtSpace a k) ∧ ∀ (k : ℤ), ∀ v ∈ wtSpace a k, a.N v ∈ wtSpace a (k + 2) := by sorry
