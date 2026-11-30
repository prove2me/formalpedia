-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.FrTan.frTanBasis_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:05.459067+00:00
-- url     : https://prove2.me/submissions/3fbcc490-91d2-4b39-8fbe-460012214120

import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_76.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartTransportSt
import Definitions.hex_92.hex_8e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanAlg
import Definitions.hex_21.hex_e6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanPf
import Theorems.hex_d3.hex_1a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrTan_tv_comb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_57.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrTanAlg_global_basis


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.FrTan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.FrTan
theorem _root_.solution (Xo : Moduli Dw l) (c : Coeff l) : FrTanBasisSt Xo c := by
  classical
  intro S _ _ y w hw
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap c.F S).injective
  let G := Xo.univ.t.G
  let ρ : 𝓞 E →+* Module.End S (TanM y.x G) := actL Xo.univ.t.act
  let χ : (E →+* ℂ) → (E →+* S) := fun σ => (algebraMap c.F S).comp (embF c σ)
  have hχ : Function.Injective χ := by
    intro σ τ h
    ext x
    have h1 := RingHom.congr_fun h x
    have h2 : embF c σ x = embF c τ x := (algebraMap c.F S).injective h1
    exact congrArg (fun z : c.F => (z : ℂ)) h2
  have hcard : Fintype.card (E →+* ℂ) = Module.finrank ℚ E := by
    convert NumberField.Embeddings.card E ℂ
  let U : Lt1 Dw → TanM y.x G := fun ℓ =>
    mkT (ovT (t := Xo.univ.t) (y.tan ℓ.1 ℓ.2)) (smT_zero_ovT (y.tan ℓ.1 ℓ.2))
  have hU : ∀ σ i (a : 𝓞 E), ρ a (U ⟨σ, i⟩) = χ σ (a : E) • U ⟨σ, i⟩ := fun σ i a =>
    tv_injective ((isEigAt_iff σ (ovT (t := Xo.univ.t) (y.tan σ i))).1 (y.eig σ i) a)
  have hcombσ : ∀ σ (cf : Fin (Dw.mult σ) → S) (W : TanM y.x G),
      IsCombAt y.x (y.u σ) cf (tv W).left ↔ ∑ i, cf i • U ⟨σ, i⟩ = W := by
    intro σ cf W
    have e := isCombAtG_iff Xo.univ.t y.x (fun j => ovT (t := Xo.univ.t) (y.tan σ j)) cf (tv W).left
    refine e.trans ⟨fun h => tv_injective ?_, fun h => ?_⟩
    · rw [tv_comb]
      exact Over.OverMorphism.ext h
    · rw [← h, tv_comb]
      rfl
  have hb : ∀ σ (W : TanM y.x G), (∀ a : 𝓞 E, ρ a W = χ σ (a : E) • W) →
      ∃! cf : Fin (Dw.mult σ) → S, ∑ i, cf i • U ⟨σ, i⟩ = W := by
    intro σ W hW
    have hT : IsTanAt y.x (tv W).left := isTanAtG_of (t := Xo.univ.t) (tv W) (tv_zero' W)
    have hE : IsEigAt c σ (tv W).left :=
      (isEigAt_iff σ (tv W)).2 fun a => congrArg tv (hW a)
    obtain ⟨cf, hcf, hu⟩ := y.basis σ _ hT hE
    exact ⟨cf, (hcombσ σ cf W).1 hcf, fun cf' h => hu cf' ((hcombσ σ cf' W).2 h)⟩
  let W0 : TanM y.x G := mkT (ovT (t := Xo.univ.t) hw) (smT_zero_ovT hw)
  obtain ⟨a, ha, hu⟩ := FrTanAlg.global_basis χ hχ hcard ρ U hU hb W0
  let e := Fintype.equivFin (Lt1 Dw)
  have hiff : ∀ a' : Lt1 Dw → S, IsCombAt y.x (m := Fintype.card (Lt1 Dw))
      (fun i => y.u (e.symm i).1 (e.symm i).2) (fun i => a' (e.symm i)) w ↔ ∑ ℓ, a' ℓ • U ℓ = W0 := by
    intro a'
    have e1 := isCombAtG_iff Xo.univ.t y.x (fun i => ovT (t := Xo.univ.t) (y.tan (e.symm i).1 (e.symm i).2))
      (fun i => a' (e.symm i)) w
    have hprod : combT y.x (fun i => ovT (t := Xo.univ.t) (y.tan (e.symm i).1 (e.symm i).2))
        (fun i => a' (e.symm i)) = tv (∑ ℓ, a' ℓ • U ℓ) := by
      rw [tv_comb]
      exact Equiv.prod_comp e.symm (fun ℓ => smT y.x (a' ℓ) (tv (U ℓ)))
    refine e1.trans ⟨fun h => tv_injective ?_, fun h => ?_⟩
    · rw [← hprod]
      exact Over.OverMorphism.ext h
    · rw [hprod, h]
      rfl
  exact ⟨a, (hiff a).2 ha, fun a' h => hu a' ((hiff a').1 h)⟩
end Formalism.MainNotions.ModuliIntegralCharts.H1.FrTan
