-- Prove2me | solution 2 for GlobalTheory.FlagMod.LowRank.exists_flagModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:34:50.17276+00:00
-- url     : https://prove2.me/submissions/e97fc2ab-ed07-479e-bc34-7c97ac11f0c0

import Mathlib
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Definitions.hex_36.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRingHomOfIsLieComb
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankEqOfExistsUniqueComb
import Definitions.hex_39.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEigenProjectorRingOfIntegers
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsOpenImmersionOfSurj
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelField
import Theorems.hex_d8.hex_b8.Thm_GlobalTheory_FlagMod_LowRank_exists_eCh
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_FlagMod_LowRank_eigFrames_top
import Theorems.hex_09.hex_a1.Thm_GlobalTheory_FlagMod_exists_gChart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)
variable {p}
namespace GlobalTheory.FlagMod.LowRank
theorem _root_.solution [IsNoetherianRing O] (p : Proj β) (hp : Dw.p ≤ 1) (hq : Dw.q ≤ 1) (hg : GenIn Y)
    (hP : PushInvertible Y.t.G Y.t.PP.L) : ∃ X : FlagModel Y, X.YY = Y.X := by
  have hm : ∀ σ, Dw.mult σ ≤ 1 := fun σ => by unfold Datum.mult; split_ifs <;> assumption
  have hc : ∀ x : Y.X, ∃ k : ECh Y p, x ∈ k.V := fun x =>
    (exists_gChart hP x).elim fun M hM => exists_eCh p hm hg M x hM
  exact ⟨ofFrames hm _ (eigFrames_top hm hc), rfl⟩
end GlobalTheory.FlagMod.LowRank
