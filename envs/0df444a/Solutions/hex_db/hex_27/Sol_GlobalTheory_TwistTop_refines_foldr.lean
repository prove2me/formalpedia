-- Prove2me | solution 1 for GlobalTheory.TwistTop.refines_foldr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:11:47.333575+00:00
-- url     : https://prove2.me/submissions/e8edb005-2b3a-4a87-921a-cce96b9ab261

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Theorems.hex_57.hex_30.Thm_GlobalTheory_TwistTop_const_triv
import Theorems.hex_66.hex_b3.Thm_GlobalTheory_TwistTop_Refines_tens_const
import Theorems.hex_8c.hex_7b.Thm_GlobalTheory_TwistTop_Const_tens_refines
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ChartGlue GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TwistTop
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k}
variable {N L T T' : HermLB p} {π : N.B.ι → L.B.ι} {s s' : (k →+* ℂ) → ℝ}
namespace GlobalTheory.TwistTop
theorem _root_.solution {κ : Type} (M : κ → HermLB p) (c : κ → (k →+* ℂ) → ℝ) (i₀ : κ)
    (h₀ : ∃ π, Refines (M i₀) L π (c i₀)) (h : ∀ i, i ≠ i₀ → Const (M i) (c i)) (l : List κ) (hl : l.Nodup) :
    (i₀ ∉ l → Const (l.foldr (fun i N => (M i).tens N) (HermLB.triv p)) (l.map c).sum) ∧
    (i₀ ∈ l → ∃ π, Refines (l.foldr (fun i N => (M i).tens N) (HermLB.triv p)) L π (l.map c).sum) := by
  induction l with
  | nil => exact ⟨fun _ => const_triv, fun h => absurd h List.not_mem_nil⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨h₁, h₂⟩ := ih hl
    refine ⟨fun hm => (h i fun e => hm (e ▸ List.mem_cons_self)).tens (h₁ fun e => hm (List.mem_cons_of_mem _ e)),
      fun hm => ?_⟩
    by_cases e : i = i₀
    · subst e
      obtain ⟨π, hπ⟩ := h₀
      exact ⟨_, hπ.tens_const (h₁ hi)⟩
    · obtain ⟨π, hπ⟩ := h₂ ((List.mem_cons.1 hm).resolve_left (Ne.symm e))
      exact ⟨_, (h i e).tens_refines hπ⟩
end GlobalTheory.TwistTop
