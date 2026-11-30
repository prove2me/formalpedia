-- Prove2me | solution 1 for GlobalTheory.GenSpread.exists_lb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:39:51.563566+00:00
-- url     : https://prove2.me/submissions/063d349f-cd86-48b2-8833-25f9a768f7ed

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSpreadsOutFromGenericFibreProper
import Theorems.hex_cb.hex_98.Thm_GlobalTheory_GenSpread_exists_lb_of_isLimit
import Theorems.hex_49.hex_fe.Thm_GlobalTheory_GenSpread_exists_forall_mem
import Theorems.hex_80.hex_66.Thm_GlobalTheory_GenSpread_exists_isPullback_stalk
import Theorems.hex_47.hex_1c.Thm_GlobalTheory_GenSpread_exists_lift_open
import Theorems.hex_76.hex_07.Thm_GlobalTheory_GenSpread_lbIso_pull_pull
import Theorems.hex_7f.hex_70.Thm_GlobalTheory_StalkLimit_nonempty_isLimit
import Theorems.hex_62.hex_27.Thm_P2M_GlobalTheory_StalkLimit_cone___fst_b63b7be6912f
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.GenSpread
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.GenSpread
theorem _root_.solution {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X X₀ : Scheme.{0}} (f : X ⟶ Sp R) [QuasiCompact f] [IsSeparated f] {φ : X₀ ⟶ X} {f₀ : X₀ ⟶ Sp K}
    (h : IsPullback φ f₀ f (spMap (algebraMap R K))) {L₀ : LB X₀} (hL : L₀.IsLB) :
    ∃ a : R, a ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (g : R →+* R'), IsUnit (g a) →
      ∀ (X' : Scheme.{0}) (π : X' ⟶ X) (f' : X' ⟶ Sp R'), π ≫ f = f' ≫ spMap g →
        ∃ L' : LB X', L'.IsLB ∧ ∀ φ' : X₀ ⟶ X', φ' ≫ π = φ → LBIso L₀ (L'.pull φ') := by
  obtain ⟨p₁, h₁⟩ := exists_isPullback_stalk h
  obtain ⟨hc⟩ := StalkLimit.nonempty_isLimit h₁
  obtain ⟨V₀⟩ : Nonempty (StalkLimit.AffNhd (genericPoint (Sp R))) := IsCofiltered.nonempty
  have : IsAffine V₀.1.toScheme := V₀.2.2
  have : CompactSpace ((StalkLimit.diagram _ f).obj V₀) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f V₀.1.ι)
  have : QuasiCompact f₀ := MorphismProperty.of_isPullback (P := @QuasiCompact) h inferInstance
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f₀
  have : IsPreimmersion φ := MorphismProperty.of_isPullback (P := @IsPreimmersion) h₁.flip inferInstance
  have hs : (pullback f V₀.1.ι).IsSeparated :=
    ⟨by rw [← terminal.comp_from (pullback.snd f V₀.1.ι)]; infer_instance⟩
  have : ((StalkLimit.diagram _ f).obj V₀).IsSeparated := hs
  have hi : Topology.IsInducing ((StalkLimit.cone h₁).π.app V₀) := by
    refine Topology.IsInducing.of_comp (g := pullback.fst f V₀.1.ι) (Scheme.Hom.continuous _)
      (Scheme.Hom.continuous _) ?_
    have := φ.isEmbedding.isInducing
    rw [← StalkLimit.cone_π_fst h₁ V₀] at this
    exact this
  obtain ⟨V, L, hL', H⟩ := exists_lb_of_isLimit (StalkLimit.diagram _ f) (fun V => (StalkLimit.cone h₁).π.app V)
    (fun i => (StalkLimit.cone h₁).w i) hc (i := V₀) (fun U W hU hW => hU.inf hW) hi L₀ hL
  obtain ⟨a, ha, Ha⟩ := exists_forall_mem V.2.1
  refine ⟨a, ha, fun R' _ g hg X' π f' e => ?_⟩
  obtain ⟨l, hl⟩ := exists_lift_open f V.1 e (Ha R' g hg)
  refine ⟨L.pull l, pull_isLB hL' _, fun φ' hφ' => ?_⟩
  have : (StalkLimit.cone h₁).π.app V = φ' ≫ l := by
    rw [← cancel_mono (pullback.fst f V.1.ι), Category.assoc, hl, hφ', StalkLimit.cone_π_fst]
  exact LBIso.trans hL (pull_isLB hL' _) (pull_isLB (pull_isLB hL' _) _) H (lbIso_pull_pull hL' φ' this)
end GlobalTheory.GenSpread
