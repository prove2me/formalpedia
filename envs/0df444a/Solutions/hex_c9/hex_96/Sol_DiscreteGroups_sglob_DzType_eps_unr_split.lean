-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.eps_unr_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:46:47.857497+00:00
-- url     : https://prove2.me/submissions/bfe0c1a3-054f-4866-bda8-efa759b2521d

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_9b.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalSplit
import Theorems.hex_14.hex_a9.Thm_DiscreteGroups_sglob_DzType_gsplit_eps
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_00.hex_c9.Thm_GlobalTheory_WeilDeligne_Unram_exists_diag
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands TensorProduct Module
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) (u : WD h) (hu : u.unr) :
    ∃ c : Fin u.lpDim → ℂˣ, ∀ ε : EpsFamily A, IsDeligneEps ε →
      ∀ ψ : AddChar (w.adicCompletion E) Circle, Continuous ψ → ψ ≠ 1 →
      ∀ x : WD h, ε E w h ψ (x.lpChar u) =
        ∏ j, ε E w h ψ (x.lpTwist (unrChar h (c j)) (isSmooth_unrChar h (c j))) := by
  obtain ⟨n, c, rfl⟩ := Unram.exists_diag hu
  have hn : (WD.mk (WDRep.diag h c)).lpDim = n := by rw [WD.lpDim_mk, Module.finrank_fin_fun]
  refine ⟨fun j => c (Fin.cast hn j), fun ε hε ψ hψ hψ1 x => ?_⟩
  rw [gsplit_eps hε ψ hψ hψ1 x n c]
  exact (Fintype.prod_equiv (finCongr hn) _ _ fun j => rfl).symm
end DiscreteGroups.sglob.DzType
