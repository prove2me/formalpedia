-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.CarPinVt.inner_V0Pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:13:49.132358+00:00
-- url     : https://prove2.me/submissions/cd745667-4180-49d5-b2cc-65187346727e

import Mathlib
import Definitions.hex_05.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtCore
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9b.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVt
import Theorems.hex_f8.hex_ae.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_inner_hsEmb
import Theorems.hex_28.hex_21.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_inner_hsVec
import Theorems.hex_22.hex_78.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_hsSum_conj
import Theorems.hex_5f.hex_81.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_hsVec_smul
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_d4.hex_fd.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_hsSum_tensor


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
    (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
    (T : ∀ j : Fin S.f, Formalism.FourierDecayAlt.D.LevTower S.G.k S.G.r (Wp (S.pl j)) (Wq (S.pl j)))
    (f : ∀ j : Fin S.f, Formalism.FourierDecayAlt.B.Mat S.G.k S.G.r → (Wq (S.pl j) →L[ℂ] Wp (S.pl j)))
    (ν' : Fin S.f → Fin (2 * S.G.r + S.G.k + 1) → ℂ) (m₀ : Fin S.f → Formalism.FourierDecayAlt.B.Mat S.G.k S.G.r)
    (τ : Fin S.f ≃ InfinitePlace X.B.I.F)
    (eP : ∀ v, Wp (S.pl (τ.symm v)) ≃ₗᵢ[ℂ] X.Vloc u v) (eQ : ∀ v, Wq (S.pl (τ.symm v)) ≃ₗᵢ[ℂ] X.Vloc u' v)
    (hVJ : VJoint X S u u' sc i0 i0' νq T f ν' m₀ τ eP eQ)
    (p q : Formalism.FourierDecayAlt.TB.Pt D.host.E) (wp wq : Point D.host.E (D.R.rS + 1))
    (hp : ptOfL (D := D) (D.R.rS + 1) p = some wp) (hq : ptOfL (D := D) (D.R.rS + 1) q = some wq)
    (hrp : ∃ γ, IsPtRep X u u' wp γ) (hrq : ∃ γ, IsPtRep X u u' wq γ)
    (hGp : ∀ v, 0 < GX X u u' D.host.rdE (gamW X u u' wp) v)
    (hGq : ∀ v, 0 < GX X u u' D.host.rdE (gamW X u u' wq) v) :
    ⟪Formalism.L2.SG.PackageTie.hsEmb (unscaledOperatorAtPointRepresentative X u u' sc i0 i0' νq wq),
              Formalism.L2.SG.PackageTie.hsEmb (unscaledOperatorAtPointRepresentative X u u' sc i0 i0' νq wp)⟫_ℂ =
      ∏ j : Fin S.f, ⟪Formalism.FourierDecayAlt.JC.vecPlace S T f ν' m₀ j (Formalism.FourierDecayAlt.C.loc (S.σ j) q),
        Formalism.FourierDecayAlt.JC.vecPlace S T f ν' m₀ j (Formalism.FourierDecayAlt.C.loc (S.σ j) p)⟫_ℂ := by
  rw [inner_hsEmb]
  rw [hsSum_tensor (X.tensU u') (X.tensU_inner u') (X.tensU_span u') (X.tensU u) (X.tensU_inner u)
    (unscaledOperatorAtPointRepresentative X u u' sc i0 i0' νq wq) (unscaledOperatorAtPointRepresentative X u u' sc i0 i0' νq wp)
    (locOp X S u u' T f ν' m₀ τ eP eQ q) (locOp X S u u' T f ν' m₀ τ eP eQ p)
    (fun x => by rw [hVJ q wq hq hrq hGq x]; rfl) (fun x => by rw [hVJ p wp hp hrp hGp x]; rfl)]
  rw [← Fintype.prod_equiv τ.symm (fun v => ⟪Formalism.FourierDecayAlt.JC.vecPlace S T f ν' m₀ (τ.symm v)
      (Formalism.FourierDecayAlt.C.loc (S.σ (τ.symm v)) q), Formalism.FourierDecayAlt.JC.vecPlace S T f ν' m₀ (τ.symm v)
      (Formalism.FourierDecayAlt.C.loc (S.σ (τ.symm v)) p)⟫_ℂ) _ (fun v => rfl)]
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold Formalism.FourierDecayAlt.JC.vecPlace
  rw [← hsVec_smul, ← hsVec_smul, inner_hsVec]
  unfold locOp
  have : FiniteDimensional ℂ (Wp (S.pl (τ.symm v))) := LinearEquiv.finiteDimensional (eP v).symm.toLinearEquiv
  exact hsSum_conj (eP v) (eQ v) _ _
end Formalism.L2.SG.Pf.Carrier.CarPinVt
