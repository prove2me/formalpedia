-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.interOn_top_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:05:15.255577+00:00
-- url     : https://prove2.me/submissions/c7ec9366-b7f3-4187-ac93-3f577501f76c

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_51.hex_fc.Thm_GlobalTheory_Cartier_CartierDiv_generatesAt_genericPoint
import Theorems.hex_2f.hex_f3.Thm_GlobalTheory_Cartier_Presents_generatesAt_rat_iff
import Theorems.hex_36.hex_68.Thm_GlobalTheory_IsAmpleLB_finiteCohTwists
import Theorems.hex_dc.hex_33.Thm_GlobalTheory_interNum_cons_eq_interNumSub
import Theorems.hex_15.hex_e8.Thm_GlobalTheory_mono_cutHom_structureModule_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
variable {Y}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution {A : Y.Dv} (f : Y.H0 A) (hf : (f : Y.Fn) ≠ 0) {d : ℕ} (Δ : Fin d → Y.Dv) :
    Y.interOn ⊤ (Fin.cons A Δ : Fin (d + 1) → Y.Dv) =
      interNumSub F (ThickeningDetermines.secIdeal (isLB_toLB A) (sec f)) fun i => Y.lb (Δ i) := by
  have := (mono_cutHom_structureModule_iff (isLB_toLB A) (sec f)).2
    (((presents_toLB A).generatesAt_rat_iff _).1 ((rat_sec f).symm ▸ generatesAt_genericPoint A hf))
  rw [interOn_top_eq_interNum, ← interNum_cons_eq_interNumSub (isLB_toLB A) (sec f)
    (fun i => isLB_toLB (Δ i)) (Y.isAmple_projective_O_one.finiteCohTwists Y.algebraMap_Γ _)]
  exact congrArg _ (funext (Fin.cases rfl fun _ => rfl))
end GlobalTheory.ProjVar.Var
