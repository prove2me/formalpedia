-- Prove2me | solution 1 for GlobalTheory.DetCondCheck.lieMult_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:51.920445+00:00
-- url     : https://prove2.me/submissions/f2e67ab9-d491-46db-85d6-1e42513a59b7

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DetCondOfNotIsSquare
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_45.hex_4e.Thm_GlobalTheory_Serre_Lie_lieMult_id_iff
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetCondCheck
namespace GlobalTheory.DetCondCheck
theorem _root_.solution {k O : Type} [Field k] [CommRing O] {G : Over (Sp k)} [GrpObj G]
    [IsCommMonObj G] (a : OAct O G) (τ : O →+* k) {n m : ℕ}
    (hn : LieMult a (𝟙 _) τ n) (hm : LieMult a (𝟙 _) τ m) : n = m := by
  obtain ⟨b⟩ := (GlobalTheory.Serre.Lie.lieMult_id_iff a τ n).mp hn
  obtain ⟨b'⟩ := (GlobalTheory.Serre.Lie.lieMult_id_iff a τ m).mp hm
  simpa using (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis b')
end GlobalTheory.DetCondCheck
