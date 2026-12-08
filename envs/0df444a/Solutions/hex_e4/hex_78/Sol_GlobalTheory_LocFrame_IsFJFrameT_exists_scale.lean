-- Prove2me | solution 1 for GlobalTheory.LocFrame.IsFJFrameT.exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:59:26.073493+00:00
-- url     : https://prove2.me/submissions/43620e97-6d51-4c66-a197-a3e5beff1aa8

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Theorems.hex_e1.hex_c4.Thm_GlobalTheory_LocFrame_fjCharT_locGL
import Theorems.hex_6d.hex_d9.Thm_GlobalTheory_LocFrame_eq_normScale
import Theorems.hex_d2.hex_a8.Thm_GlobalTheory_LocFrame_scale_of_isNormalFrame
import Theorems.hex_78.hex_c0.Thm_GlobalTheory_LocFrame_ne_zero_of_locChar_ne_one
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
open GlobalTheory.RootEx (N)
open Finset (range)
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
variable {V X : HSp D} {τ : D.host.E →ₐ[D.host.F] Fv D.host.F v}
  {jX : Matrix (Fin V.rank) (Fin X.rank) D.host.E} {a : ℕ → Fin V.rank → D.host.E}
  {γ : LatFrame (Fv D.host.F v) n (Fin X.rank)} {β : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank)}
  {κ t : ℕ → Fv D.host.F v} {ψ : AddChar (AF D.host.F) ℂ} (hψ : ∀ x, ‖ψ x‖ = 1) {θ : Fv D.host.F v}
  {U : Subgroup (GL (n ⊕ Fin c) (Fv D.host.F v))} {χ : GA D V → ℂ}
variable {V₀ A L L' : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (o : OrthDec V₀ A L) {ζ : Fin L.rank → D.host.E}
variable {γ : LatFrame (Fv D.host.F v) n (Fin V₀.rank)}
namespace GlobalTheory.LocFrame
namespace IsFJFrameT
theorem _root_.solution (h1 : locChar ψ hψ θ ≠ 1) (h : IsFJFrameT ψ d ζ (locChar ψ hψ θ) τ β γ) :
    ∃ t₀, IsScaled V V₀ τ d.i₀ (fourierJacobiVectors d) γ β (normScale θ (fun i => τ (coef ρ (D.host.xi0⁻¹ * hQ L ζ ζ) i)) t₀) := by
  obtain ⟨t, ht⟩ := h.2.1
  refine ⟨t 0, ht.1, fun i => ?_⟩
  rw [ht.2, eq_normScale (ne_zero_of_locChar_ne_one hψ h1) (fun i hi => scale_of_isNormalFrame hψ h1 ht
    (fun _ hg => fjCharT_locGL ψ d ζ h.1 ht (Subgroup.mem_inf.1 hg).1) (fun _ hg => Subgroup.mem_inf.2 ⟨hg _, hg _⟩) h.2 hi) i.2]
end IsFJFrameT
end GlobalTheory.LocFrame
