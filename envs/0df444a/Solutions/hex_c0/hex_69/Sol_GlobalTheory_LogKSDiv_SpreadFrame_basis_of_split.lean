-- Prove2me | solution 1 for GlobalTheory.LogKSDiv.SpreadFrame.basis_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T14:48:54.316778+00:00
-- url     : https://prove2.me/submissions/1abb88ea-0487-4d1c-80f2-2140a96ded20

import Mathlib
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPairDForm
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_5e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadEigenFrameLieAlgebraToroidalComponen
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.SpreadFrame
open scoped Matrix
namespace GlobalTheory.LogKSDiv.SpreadFrame
theorem _root_.solution {S M ι : Type} [CommRing S] [AddCommGroup M] [Module S M] [Fintype ι] [DecidableEq ι]
    (p : ι → Module.End S M) (hsum : ∑ τ, p τ = 1) (W : ι → Submodule S M) (hp1 : ∀ τ m, p τ m ∈ W τ)
    (hp2 : ∀ mm : ι → M, (∀ σ, mm σ ∈ W σ) → ∀ τ, p τ (∑ σ, mm σ) = mm τ)
    {κ : ι → Type} [∀ τ, Fintype (κ τ)] (b : ∀ τ, κ τ → M) (hb : ∀ τ i, b τ i ∈ W τ)
    (hbu : ∀ τ w, w ∈ W τ → ∃! a : κ τ → S, w = ∑ i, a i • b τ i) :
    ∀ v, ∃! a : (Σ τ, κ τ) → S, v = ∑ j, a j • b j.1 j.2 := by
  intro v
  have split : ∀ a : (Σ τ, κ τ) → S, ∑ j, a j • b j.1 j.2 = ∑ τ, ∑ i, a ⟨τ, i⟩ • b τ i :=
    fun a => Fintype.sum_sigma _
  choose c hc hcu using fun τ => hbu τ (p τ v) (hp1 τ v)
  refine ⟨fun j => c j.1 j.2, ?_, fun a ha => ?_⟩
  · show v = _
    rw [split]
    calc v = (∑ τ, p τ) v := by rw [hsum]; rfl
      _ = _ := by rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun τ _ => hc τ
  · funext j
    obtain ⟨τ, i⟩ := j
    have ha : v = _ := ha
    rw [split] at ha
    have hm : ∀ σ, (∑ i, a ⟨σ, i⟩ • b σ i) ∈ W σ := fun σ =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb σ i)
    have e := hp2 _ hm τ
    rw [← ha] at e
    exact congrFun (hcu τ (fun i => a ⟨τ, i⟩) e) i
end GlobalTheory.LogKSDiv.SpreadFrame
