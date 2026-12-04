-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.CarPinVt.vtTensor_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:30:27.909392+00:00
-- url     : https://prove2.me/submissions/a1b13085-e759-4b5b-b00c-0810145fedce

import Mathlib
import Definitions.hex_05.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtCore
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9b.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVt
import Theorems.hex_5f.hex_c6.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_inner_zero_of
import Theorems.hex_21.hex_ed.Thm_P2M_Formalism_L2_SG_Pf_Carrier_CarPinVt_inner_zero_of__8daf7670ba76
import Theorems.hex_b6.hex_98.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_rhs_zero
import Theorems.hex_47.hex_20.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_vt_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinVt
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
namespace Formalism.L2.SG.Pf.Carrier.CarPinVt
theorem _root_.solution (S : Formalism.FourierDecayAlt.C.HidaSetting D.host.E Wp Wq) (u u' : D.what₂.Word) (sc : ℝ)
    (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (FdN FdN' : Set X.B.I.Ginf) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
    (T : ∀ j : Fin S.f, Formalism.FourierDecayAlt.D.LevTower S.G.k S.G.r (Wp (S.pl j)) (Wq (S.pl j)))
    (f : ∀ j : Fin S.f, Formalism.FourierDecayAlt.B.Mat S.G.k S.G.r → (Wq (S.pl j) →L[ℂ] Wp (S.pl j)))
    (ν' : Fin S.f → Fin (2 * S.G.r + S.G.k + 1) → ℂ) (m₀ : Fin S.f → Formalism.FourierDecayAlt.B.Mat S.G.k S.G.r)
    (τ : Fin S.f ≃ InfinitePlace X.B.I.F)
    (eP : ∀ v, Wp (S.pl (τ.symm v)) ≃ₗᵢ[ℂ] X.Vloc u v) (eQ : ∀ v, Wq (S.pl (τ.symm v)) ≃ₗᵢ[ℂ] X.Vloc u' v)
    (hVJ : VJoint X S u u' sc i0 i0' νq T f ν' m₀ τ eP eQ) (hPt : PtSome S) (hW : WtTie X S u u')
    (hL : LZero X u u' sc i0 i0' FdN FdN' νq) (hR : RZero X S u u' T f ν' m₀) :
    Formalism.FourierDecayAlt.JCT.VtTensor S T f ν' m₀ (VtPt X u u' sc i0 i0' FdN FdN' νq) := by
  intro p q hpP hqP
  obtain ⟨wp, hp⟩ := hPt p hpP
  obtain ⟨wq, hq⟩ := hPt q hqP
  by_cases gp : GoodPt X u u' wp
  · by_cases gq : GoodPt X u u' wq
    · exact vt_good X S u u' sc i0 i0' FdN FdN' νq T f ν' m₀ τ eP eQ hVJ hW p q wp wq hp hq gp gq
    · rw [rhs_zero S T f ν' m₀ p q (Or.inr (hR q wq hq gq))]
      exact inner_zero_of' _ _ (hL q wq hq gq)
  · rw [rhs_zero S T f ν' m₀ p q (Or.inl (hR p wp hp gp))]
    exact inner_zero_of _ _ (hL p wp hp gp)
end Formalism.L2.SG.Pf.Carrier.CarPinVt
