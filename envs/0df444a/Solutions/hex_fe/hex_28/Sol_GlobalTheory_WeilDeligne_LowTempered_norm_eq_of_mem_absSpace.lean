-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.LowTempered.norm_eq_of_mem_absSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:24:01.877947+00:00
-- url     : https://prove2.me/submissions/cf86e417-e701-4785-bc65-55165ab3e3b0

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_b9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceLeEigenspacePow
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
import Definitions.hex_af.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestWeightTwistMonodromyFree
import Theorems.hex_3d.hex_c8.Thm_GlobalTheory_WeilDeligne_iSupIndep_absSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.LowTempered
namespace GlobalTheory.WeilDeligne.LowTempered
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (r : ℝ) (β : ℂ) (v : V) (hv0 : v ≠ 0)
    (hr : v ∈ absSpace f r) (hβ : f v = β • v) : ‖β‖ = r := by
  by_contra hne
  have hind := (iSupIndep_absSpace f (r := id) Function.injective_id).pairwiseDisjoint hne
  have h1 : v ∈ absSpace f ‖β‖ := by
    have : v ∈ f.eigenspace β := Module.End.mem_eigenspace_iff.2 hβ
    exact (le_iSup₂ (f := fun (α : ℂ) (_ : ‖α‖ = ‖β‖) => f.eigenspace α) β rfl) this
  exact hv0 ((Submodule.disjoint_def.1 hind) v h1 hr)
end GlobalTheory.WeilDeligne.LowTempered
