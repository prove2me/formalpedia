-- Prove2me | Theorems.hex_3f.hex_31.Thm_GlobalTheory_ZH_IntegralSum_hasSum_integral
-- name    : GlobalTheory.ZH.IntegralSum.hasSum_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:35:13.468341+00:00
-- url     : https://prove2.me/theorems/3f3136c1-afbe-577d-b1cf-bc8e8dd8f062
-- title:
--   Integral Sum: has Sum integral
-- statement:
--   The Integral Sum construction uses the has Sum integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelPoint.lean#L161-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelPoint.lean#L161-L204

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteValues
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Definitions.hex_84.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelPoint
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.IntegralSum
open GlobalTheory.FormalValue Filter Topology ReciprocityTheory.ChartRestriction.G.DVR
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)

theorem GlobalTheory.ZH.IntegralSum.hasSum_integral (c : Sp (OO p) ⟶ u.G.left) (b₀ : Sp (OO p) ⟶ u.D.toPre.P.A.left)
    (ce : ∀ e, Sp (OO p ⧸ u.lev e) ⟶ (thickObj u.V (IsLocalRing.maximalIdeal u.V) e u.G).left)
    (hce : ∀ e, ce e ≫ fGl (IsLocalRing.maximalIdeal u.V) u.G e = spMap (Ideal.Quotient.mk (u.lev e)) ≫ c)
    (hbe : ∀ e, ce e ≫ pGl u.U.toUnifPre e = spMap (Ideal.Quotient.mk (u.lev e)) ≫ b₀)
    {jL : u.U.LG.L.ι} (hL : ⊤ ≤ c ⁻¹ᵁ u.U.LG.L.U jL) (d : u.D.toPre.P.A.left → u.D.toPre.P.L.ι)
    (hd : ∀ y, y ∈ u.D.toPre.P.L.U (d y)) (x : u.D.toPre.X → OO p)
    (hx : ∀ e χ, Ideal.Quotient.mk (u.lev e) (x χ) = valR (ce e) _
      (((u.U.gt e).t χ).s (fun i => d ((b₀ ≫ u.D.toPre.Oφ (𝟙 _) χ i) (cpt _)))).val)
    (ω : PadicAlgCl p) (ωe : ℕ → OO p) (hω : Tendsto (fun e => (ωe e : PadicAlgCl p)) atTop (𝓝 ω))
    (hωe : ∀ e, Ideal.Quotient.mk (u.lev e) (ωe e) = wVal u.U.toUnifPre e (ce e) jL (d (b₀ (cpt _))))
    {k : ℕ} (σ : H0 u.U.LG.L k) (f : ∀ α, u.D.toPre.SecB k α) (hE : ∀ e, u.U.toUnifPre.ExpandsAt e k σ f) :
    HasSum (fun α => ((valR b₀ _ ((f α).f (fun i => d ((b₀ ≫ u.D.toPre.famφB α i) (cpt _)))) * x α : OO p) :
      PadicAlgCl p)) (ω ^ k * (secVal u.U.toUnifPre σ c jL : OO p)) := by sorry
