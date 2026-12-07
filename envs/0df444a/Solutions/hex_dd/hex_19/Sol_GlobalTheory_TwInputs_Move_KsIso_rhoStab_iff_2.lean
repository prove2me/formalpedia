-- Prove2me | solution 2 for GlobalTheory.TwInputs.Move.KsIso.rhoStab_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:34:12.922099+00:00
-- url     : https://prove2.me/submissions/f6e2c8c1-a77c-44e9-ae1d-4d149a60faa7

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
import Definitions.hex_cd.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.TwInputs.Move
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Ks
variable {LL LL' LL'' Ks Ks' Ks'' WL WL' WL'' G G' G'' : Type} [Field LL] [Field LL'] [Field LL'']
  [Field Ks] [NumberField Ks] [Algebra Ks LL] [Field Ks'] [NumberField Ks'] [Algebra Ks' LL']
  [Field Ks''] [NumberField Ks''] [Algebra Ks'' LL'']
  [AddCommGroup WL] [Module LL WL] [Module Ks WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
  [AddCommGroup WL'] [Module LL' WL'] [Module Ks' WL'] [Module (𝓞 Ks') WL'] [IsScalarTower (𝓞 Ks') Ks' WL']
  [AddCommGroup WL''] [Module LL'' WL''] [Module Ks'' WL''] [Module (𝓞 Ks'') WL''] [IsScalarTower (𝓞 Ks'') Ks'' WL'']
  {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
  {W' : (LL' →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W' σ)] [∀ σ, InnerProductSpace ℂ (W' σ)]
  {W'' : (LL'' →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W'' σ)] [∀ σ, InnerProductSpace ℂ (W'' σ)]
  [Group G] [Group G'] [Group G'']
namespace KsIso
variable {ι : LL →+* LL'} {eK : Ks ≃+* Ks'} {γ : G ≃* G'} {A : Arith.FormsL LL Ks WL W G} {A' : Arith.FormsL LL' Ks' WL' W' G'}
theorem stab_iff (q : KsIso ι eK γ A A') :
    (∀ g x, x ∈ A.WK → A.ρ g x ∈ A.WK) ↔ ∀ g x, x ∈ A'.WK → A'.ρ g x ∈ A'.WK := by
  refine ⟨fun h g x hx => ?_, fun h g x hx => ?_⟩
  · have := (q.rho (γ.symm g) (q.φ.symm ⟨x, hx⟩) ⟨_, h _ _ (q.φ.symm ⟨x, hx⟩).2⟩).1 rfl
    rw [γ.apply_symm_apply, q.φ.apply_symm_apply] at this
    exact this ▸ Subtype.property _
  · have := (q.rho g ⟨x, hx⟩ (q.φ.symm ⟨_, h (γ g) _ (q.φ ⟨x, hx⟩).2⟩)).2 (by rw [q.φ.apply_symm_apply])
    exact this ▸ Subtype.property _
end KsIso
end Ks
end GlobalTheory.TwInputs.Move
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R R' : Ranks} {H : Host R} {H' : Host R'} {what₂ : Rows.Data R} {rows' : Rows.Data R'}
  [NumberField what₂.LL] [StarRing what₂.LL] [NumberField rows'.LL] [StarRing rows'.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {LL0' : IntermediateField ℚ rows'.LL} {N : NData R H what₂} {N' : NData R' H' rows'}
  {tw : NTw R H what₂ LL0 N} {tw' : NTw R' H' rows' LL0' N'}
variable {S : NX.RatDat tw} {S' : NX.RatDat tw'} {ι : what₂.LL →+* rows'.LL} {e : ↥LL0' ≃+* ↥LL0} {i : tw.Tw} {i' : tw'.Tw}
  {b : Bool} {κ : tw.O i ≃+* tw'.O i'} {eK : S.Ks ≃+* S'.Ks} {γ : S.G ≃* S'.G} {j j' : ℕ}
variable (s : Scal ι e i i' b κ) (q : KsIso ι eK γ (S.A j) (S'.A j'))
include q
theorem solution : NX.RhoStab S j ↔ NX.RhoStab S' j' := by
  exact q.stab_iff
