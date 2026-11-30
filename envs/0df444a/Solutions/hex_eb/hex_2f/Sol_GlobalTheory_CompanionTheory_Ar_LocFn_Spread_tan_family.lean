-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Spread.tan_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:27.4082+00:00
-- url     : https://prove2.me/submissions/5274b88b-4cfc-4e39-8c14-bf8112f52991

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EigenBasisIffTangentBasis
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsTangentVectorBasisAtPointBaseChange
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_dd.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Spread
theorem _root_.solution {B : Type} [CommRing B] {xB : Sp B ⟶ Xo.X}
    {uu : ∀ τ : E →+* ℂ, Fin (D.mult τ) → (Sp (DualNumber B) ⟶ Xo.univ.t.G.left)}
    {n : ℕ} (e : Fin n ≃ Σ τ : E →+* ℂ, Fin (D.mult τ))
    (h : GlobalTheory.Frames.TanBasis xB (fun j => uu (e j).1 (e j).2)) (τ : E →+* ℂ) (k : Fin (D.mult τ)) :
    Formalism.L2.Pj.IsTanAt xB (uu τ k) :=
  (fun p : (Σ τ : E →+* ℂ, Fin (D.mult τ)) => by
    obtain ⟨j, rfl⟩ := e.surjective p
    exact h.1 j : ∀ p : (Σ τ : E →+* ℂ, Fin (D.mult τ)), Formalism.L2.Pj.IsTanAt xB (uu p.1 p.2)) ⟨τ, k⟩
end GlobalTheory.CompanionTheory.Ar.LocFn.Spread
