-- Prove2me | solution 1 for GlobalTheory.Conormal.exists_isVB_conormal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:03:42.115527+00:00
-- url     : https://prove2.me/submissions/d3e6b7f5-b8f7-43e4-ae69-966ddccd2399

import Mathlib
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
import Theorems.hex_94.hex_42.Thm_GlobalTheory_Conormal_exists_isFrame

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self homOfLinear homOfLinear_app)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections appLEAlgebra)
open GlobalTheory.DualPull (adj adj_app pull_ext appLE_resG resG_appLE)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.Conormal
variable {S S' S'' X X' X'' : Scheme.{0}}
variable {π : X ⟶ S} {e : S ⟶ X} {F F' : S.Modules} {U V V' : S.Opens} {W W' : X.Opens}
variable (he : e ≫ π = 𝟙 S)
include he
theorem solution [QuasiCompact e] [Smooth π] [PreconnectedSpace S] :
    ∃ n, IsVB (conormal e) n := by
  let r (x : S) := Module.finrank (S.presheaf.stalk x) ((conormal e).presheaf.stalk x :)
  have hr {U : S.Opens} {n : ℕ} {s : Fin n → Γ(conormal e, U)} (hs : IsFrame s) {x : S}
      (hx : x ∈ U) : r x = n := by simpa using Module.finrank_eq_card_basis (hs.stalkBasis x hx)
  have hc : IsLocallyConstant r := (IsLocallyConstant.iff_exists_open r).2 fun x =>
    have ⟨U, _, _, hx, hs⟩ := exists_isFrame he x
    ⟨U, U.isOpen, hx, fun _ hy => (hr hs hy).trans (hr hs hx).symm⟩
  obtain ⟨n, hn⟩ := hc.exists_eq_const
  refine ⟨n, fun x => ?_⟩
  obtain ⟨U, m, s, hx, hs⟩ := exists_isFrame he x
  obtain rfl : m = n := (hr hs hx).symm.trans (congrFun hn x)
  exact ⟨U, s, hx, hs⟩
