-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartFin.exists_secVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:16:06.251352+00:00
-- url     : https://prove2.me/submissions/2c040c9f-6ca2-41c7-9249-4c2aea9e34be

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
import Theorems.hex_fc.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_genMap_germ
import Theorems.hex_47.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_secVal_res
import Theorems.hex_33.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_secVal_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.ChartFin
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω) ⟶ X} (hall : ∀ q : X, genPt ξ ⤳ q)
    (hinj : ∀ p : Cpt ξ, Function.Injective (genMap ξ p)) (U : X.Opens) (h : genPt ξ ∈ U) (a : Ω)
    (ha : ∀ q (_ : q ∈ U), a ∈ regAt ξ ⟨q, hall q⟩) : ∃ s : Γ(X, U), secVal ξ U h s = a := by
  have key : ∀ q : U, ∃ (V : X.Opens) (_ : q.1 ∈ V) (i : V ⟶ U) (s : Γ(X, V)) (hV : genPt ξ ∈ V),
      secVal ξ V hV s = a := by
    intro q
    obtain ⟨g, hg⟩ := ha q.1 q.2
    obtain ⟨V, hqV, s, rfl⟩ := X.presheaf.germ_exist g
    have hV : genPt ξ ∈ V := (hall q.1).mem_open V.isOpen hqV
    have hVU : genPt ξ ∈ V ⊓ U := ⟨hV, h⟩
    refine ⟨V ⊓ U, ⟨hqV, q.2⟩, homOfLE inf_le_right, X.presheaf.map (homOfLE inf_le_left).op s, hVU, ?_⟩
    exact (secVal_res ξ (homOfLE inf_le_left) hVU hV s).trans ((genMap_germ ξ hV hqV (hall q.1) s).symm.trans hg)
  choose V hq i s hV hs using key
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.presheaf V s := by
    intro p q
    have hpq : genPt ξ ∈ V p ⊓ V q := ⟨hV p, hV q⟩
    have hI := secVal_injective hall hinj (V p ⊓ V q) hpq
    have e : secVal ξ (V p ⊓ V q) hpq (X.presheaf.map (Opens.infLELeft (V p) (V q)).op (s p)) =
        secVal ξ (V p ⊓ V q) hpq (X.presheaf.map (Opens.infLERight (V p) (V q)).op (s q)) := by
      rw [secVal_res ξ _ hpq (hV p), secVal_res ξ _ hpq (hV q), hs, hs]
    exact hI e
  obtain ⟨t, ht, -⟩ := X.sheaf.existsUnique_gluing' V U i
    (fun q hq' => Opens.mem_iSup.2 ⟨⟨q, hq'⟩, hq ⟨q, hq'⟩⟩) s hcomp
  refine ⟨t, ?_⟩
  have e := ht ⟨genPt ξ, h⟩
  rw [← secVal_res ξ (i ⟨genPt ξ, h⟩) (hV ⟨genPt ξ, h⟩) h t]
  exact (congrArg _ e).trans (hs _)
end GlobalTheory.CompanionTheory.Ar.ChartFin
