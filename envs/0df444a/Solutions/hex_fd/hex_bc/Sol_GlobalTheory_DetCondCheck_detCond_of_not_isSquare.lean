-- Prove2me | solution 1 for GlobalTheory.DetCondCheck.detCond_of_not_isSquare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:38.967123+00:00
-- url     : https://prove2.me/submissions/48ccff8b-1932-453c-bcfd-957f8444899c

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DetCondOfNotIsSquare
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.DetCondCheck
theorem _root_.solution {H : Host E} (D : Datum H) {S : Scheme.{0}} {G : Over S} [GrpObj G]
    (a : OAct (𝓞 E) G) {k : Type} [Field k] (hk : ¬ IsSquare (-(H.d : k))) (t : Sp k ⟶ S) (ρ : k) :
    DetCond D a t ρ := fun τ =>
  (hk ⟨τ H.rt, by rw [← sq, ← map_pow, H.rt_sq]; simp⟩).elim
end GlobalTheory.DetCondCheck
