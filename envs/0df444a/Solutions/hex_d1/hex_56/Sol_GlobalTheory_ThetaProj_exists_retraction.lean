-- Prove2me | solution 1 for GlobalTheory.ThetaProj.exists_retraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:40:46.487157+00:00
-- url     : https://prove2.me/submissions/6a10ced2-0e7b-49fc-9891-78aa4fb13b32

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_ZModPerp_baer_of_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ThetaProj
namespace GlobalTheory.ThetaProj
theorem _root_.solution {n d : ℕ} [NeZero n] {Γ : Type} [AddCommGroup Γ] [Module (ZMod n) Γ]
    (T : AddSubgroup Γ) (e : T ≃+ (Fin d → ZMod n)) : ∃ p : Γ →+ T, ∀ t : T, p t = t := by
  let T' : Submodule (ZMod n) Γ := AddSubgroup.toZModSubmodule n T
  let e' : T' →+ (Fin d → ZMod n) :=
    { toFun := fun x => e ⟨x.1, x.2⟩
      map_zero' := map_zero e
      map_add' := fun x y => map_add e ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ }
  obtain ⟨f, hf⟩ := (ZModPerp.baer_of_free (n := n) (Fin d → ZMod n)).extension_property
    T'.subtype T'.subtype_injective (e'.toZModLinearMap n)
  refine ⟨e.symm.toAddMonoidHom.comp f.toAddMonoidHom, fun t => ?_⟩
  have : f t = e t := LinearMap.congr_fun hf ⟨t.1, t.2⟩
  simp [this]
end GlobalTheory.ThetaProj
