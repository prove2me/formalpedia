-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeConj.hodgeInnerProduct_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:21:07.752924+00:00
-- url     : https://prove2.me/submissions/b64e7404-c667-4d10-925d-0a09a35d14b1

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate
import Theorems.hex_e0.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_isGrpPullback_tw
import Theorems.hex_19.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_form_conj
import Theorems.hex_3a.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_isAH_cjU
import Theorems.hex_fa.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_isDiff_cj
import Theorems.hex_39.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_isTan_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj
namespace GlobalTheory.CompanionTheory.Ar.HodgeConj
theorem _root_.solution {X : Scheme.{0}} {G : Over X} [GrpObj G] {L : LB G.left} {z : Sp ℂ ⟶ X}
    {v w : epsAt z ⟶ G} {v' w' : epsAt (cc ≫ z) ⟶ G} {c : ℂ}
    (hv : v'.left = spMap (dualMap (starRingEnd ℂ)) ≫ v.left)
    (hw : w'.left = spMap (dualMap (starRingEnd ℂ)) ≫ w.left) (h : HodgeIP G L z v w c) :
    HodgeIP G L (cc ≫ z) v' w' (starRingEnd ℂ c) := by
  obtain ⟨hL, tv, tw', A, _, φ, g, u, Hm, χ, a', b', a, b, h1, h2, h3, h4, h5, h6, rfl⟩ := h
  refine ⟨hL, isTan_conj hv tv, isTan_conj hw tw', tw A, inferInstance, φ, g, cjU u, Hm.map (starRingEnd ℂ), _,
    cjV a', cjV b', star a, star b, isGrpPullback_tw h1, isAH_cjU u h2, ?_, ?_, isDiff_cj u h5, isDiff_cj u h6, ?_⟩
  · rw [hv, ← h3]
    show (spMap (dualMap (starRingEnd ℂ)) ≫ a'.left) ≫ φ = _
    rw [Category.assoc]
  · rw [hw, ← h4]
    show (spMap (dualMap (starRingEnd ℂ)) ≫ b'.left) ≫ φ = _
    rw [Category.assoc]
  · rw [form_conj]
    simp
end GlobalTheory.CompanionTheory.Ar.HodgeConj
