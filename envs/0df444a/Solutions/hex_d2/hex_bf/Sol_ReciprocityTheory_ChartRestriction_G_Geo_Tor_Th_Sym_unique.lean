-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.Th.Sym.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:03:10.240921+00:00
-- url     : https://prove2.me/submissions/9ab63dec-5b84-4091-ae7d-fc7375f9fef0

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Theorems.hex_c0.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_pow_f
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {A U : Type} [CommGroup A] [CommGroup U]
variable {ν ν' : A → U} {N : ℕ} {g h : Th A U}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Th.Sym
theorem _root_.solution (hN : Odd N) (s : g.Sym ν N) (t : h.Sym ν N) (ex : g.x = h.x) {c : U} (e : ∀ y, g.f y = c * h.f y) :
    g = h := by
  have p : c ^ N = 1 := by
    have a := congrArg (fun q : Th A U => q.f 1) s.pow
    have b := congrArg (fun q : Th A U => q.f 1) t.pow
    simp only [Th.pow_f, e, ex, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at a b
    rw [b] at a; exact (_root_.mul_one _).symm.trans a
  have q : c ^ 2 = 1 := by
    have a := congrArg Additive.ofMul (s.sym 1)
    have b := congrArg Additive.ofMul (t.sym 1)
    apply Additive.ofMul.injective
    simp only [e, ex, ofMul_mul, ofMul_pow, ofMul_one] at a b ⊢
    linear_combination (norm := abel) a - b
  obtain ⟨m, rfl⟩ := hN
  rw [pow_succ, pow_mul, q, one_pow, _root_.one_mul] at p
  exact Th.ext ex (funext fun y => by rw [e, p, _root_.one_mul])
end Th.Sym
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
