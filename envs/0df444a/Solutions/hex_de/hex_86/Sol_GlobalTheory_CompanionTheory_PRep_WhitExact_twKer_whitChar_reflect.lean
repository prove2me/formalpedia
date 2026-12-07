-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PRep.WhitExact.twKer_whitChar_reflect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:19:10.292483+00:00
-- url     : https://prove2.me/submissions/d3ebd82a-82b1-49b6-81f5-7aa589a9f8c5

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_79.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactSubgroupOfFinset
import Definitions.hex_7c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwKerWhitCharReflect
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_95.hex_27.Thm_GlobalTheory_CompanionTheory_PRep_JacExact_twKer_reflect
import Theorems.hex_4f.hex_78.Thm_GlobalTheory_CompanionTheory_UnipExhaust_exists_compact_subgroup_of_finset
import Theorems.hex_c1.hex_ef.Thm_GlobalTheory_Whittaker_isSmoothChar_whitChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PRep GlobalTheory.CompanionTheory.PRep.WhitExact
namespace GlobalTheory.CompanionTheory.PRep.WhitExact
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ∀ (N : ℕ) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GL (Fin N) k) V) (σ : Representation ℂ (GL (Fin N) k) W), IsSmooth π → IsSmooth σ → ∀ f : V →ₗ[ℂ] W, Function.Injective f → (∀ g v, f (π g v) = σ g (f v)) → ∀ v : V, f v ∈ twKer σ (unipB k (Fin N)) (whitChar ψ N) → v ∈ twKer π (unipB k (Fin N)) (whitChar ψ N) := by
  intro k _ _ _ _ ψ hψ N V W _ _ _ _ π σ hπ hσ f hf hfg v hv
  exact GlobalTheory.CompanionTheory.PRep.JacExact.twKer_reflect π σ hπ hσ _ _
    (GlobalTheory.Whittaker.isSmoothChar_whitChar hψ)
    (fun s hs => GlobalTheory.CompanionTheory.UnipExhaust.exists_compact_subgroup_of_finset k N s hs) f hf hfg v hv
end GlobalTheory.CompanionTheory.PRep.WhitExact
