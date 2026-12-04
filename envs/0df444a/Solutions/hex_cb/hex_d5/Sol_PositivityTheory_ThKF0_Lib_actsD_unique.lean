-- Prove2me | solution 1 for PositivityTheory.ThKF0.Lib.actsD_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:32:44.817435+00:00
-- url     : https://prove2.me/submissions/584a9677-b13f-44f3-a4f8-9dabe5fccf21

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_0a.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopology
import Definitions.hex_d0.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExpAlt
import Definitions.hex_1e.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_NormIteratedFDerivIdLeOneAdd
import Theorems.hex_ad.hex_ce.Thm_PositivityTheory_ThKF0_Lib_rOf_add
import Theorems.hex_36.hex_e1.Thm_PositivityTheory_ThKF0_Lib_actsD_dop
import Theorems.hex_7f.hex_dd.Thm_PositivityTheory_ThKF0_Lib_pureA_pt
import Theorems.hex_59.hex_ea.Thm_GlobalTheory_CompanionTheory_SW_Core_AfTop_finiteAdele_topology
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open scoped TensorProduct SchwartzMap LineDeriv ComplexConjugate
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Lib
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
open scoped Classical
theorem solution (M : Model σ Y W) {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ)
    {u : Matrix (Fin n) (Fin d) (AE F E)} (hu : At (evI F) u) {f f₁ : SInf F (Fin n × Fin d)}
    (h : ActsD (evI F) (M.heisLine ψ u) f f₁) : f₁ = dop (aOf M u) (lOf M u) f := by
  have exists_sb_one : ∃ g ∈ SB (Fin n × Fin d → FiniteAdeleRing (𝓞 F) F), g 0 = 1 := by
    obtain ⟨-, -, -, hc, ho, -⟩ := GlobalTheory.CompanionTheory.SW.Core.AfTop.finiteAdele_topology F
    haveI : T2Space (GlobalTheory.CompanionTheory.SW.Core.A F) := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField F
    have hcl : IsClosed (GlobalTheory.CompanionTheory.SW.Core.Oh F) := hc.isClosed
    let S : Set (Fin n × Fin d → FiniteAdeleRing (𝓞 F) F) := Set.pi Set.univ fun _ => GlobalTheory.CompanionTheory.SW.Core.Oh F
    have hS : IsClopen S := ⟨isClosed_set_pi fun _ _ => hcl, isOpen_set_pi Set.finite_univ fun _ _ => ho⟩
    have hSc : IsCompact S := isCompact_univ_pi fun _ => hc
    have h0 : (0 : Fin n × Fin d → FiniteAdeleRing (𝓞 F) F) ∈ S := fun i _ v => by
      show (0 : _) ∈ _
      exact zero_mem _
    refine ⟨S.indicator 1, ⟨?_, HasCompactSupport.intro hSc fun x hx => Set.indicator_of_notMem hx _⟩, by simp [h0]⟩
    have h1 : IsLocallyConstant (⇑(LocallyConstant.charFn ℂ hS)) := (LocallyConstant.charFn ℂ hS).isLocallyConstant
    rwa [LocallyConstant.coe_charFn] at h1
  have tens_rOf : ∀ (f : (Fin n × Fin d → mixedEmbedding.mixedSpace F) → ℂ)
      (g : (Fin n × Fin d → FiniteAdeleRing (𝓞 F) F) → ℂ),
      tens (evI F) f (rOf g) = pureA F f g := fun f g => rfl
  obtain ⟨g, hg, h0⟩ := exists_sb_one
  ext x
  have hr : Rest (evI F) f (rOf g) := ⟨fun x z hz => rOf_add g x z hz, Submodule.subset_span ⟨f, g, hg, rfl⟩⟩
  have h1 := h _ hr (pt x 0)
  have h2 := actsD_dop M hψ hu f _ hr (pt x 0)
  have := h1.unique h2
  simpa [tens_rOf, pureA_pt, h0] using this
