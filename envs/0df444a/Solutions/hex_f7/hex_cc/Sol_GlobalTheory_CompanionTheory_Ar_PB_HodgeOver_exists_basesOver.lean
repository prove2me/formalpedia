-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.HodgeOver.exists_basesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T10:32:09.488439+00:00
-- url     : https://prove2.me/submissions/fa57374a-05e9-47d3-a07d-508dfeb771de

import Mathlib
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFinsetOfMemNhds
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Theorems.hex_67.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_PB_nonempty_basis_Vgen
import Theorems.hex_9c.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_HodgeOver_exists_basis
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S S' S'' : Finset ℕ}
  {Ω Ω' Ω'' : Type} [Field Ω] [Field Ω'] [Field Ω''] {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K'']
  {J : K → Type} {J' : K' → Type} {J'' : K'' → Type} {x : (Σ k, J k) → Ω} {x' : (Σ k, J' k) → Ω'}
  {x'' : (Σ k, J'' k) → Ω''}
variable {A' : HodgeCpt Y S' x'} {A : HodgeCpt Y S x} {h : A'.X ⟶ A.X} {i : Ω →+* Ω'} {j : A.Li →+ A'.Li}
namespace GlobalTheory.CompanionTheory.Ar.PB
namespace HodgeOver
theorem _root_.solution (a : HodgeOver A' A h i j) (bW : WBases A) (bO : OmBases A) :
    ∃ (bW' : WBases A') (bO' : OmBases A'), BasesOver i j bW' bO' bW bO := by
  choose bW' hW using fun τ => a.exists_basis (.inl τ) (bW τ)
  have key : ∀ τ, ∃ b' : Module.Basis (Fin D.q) Ω' (Module.Dual Ω' (A'.Vgen (.inr τ))),
      ∀ k (v : A.Vgen (.inr τ)) (v' : A'.Vgen (.inr τ)), (v' : A'.Li) = j v → b' k v' = i (bO τ k v) := fun τ => by
    obtain ⟨B⟩ := nonempty_basis_Vgen A (.inr τ)
    have := Module.Finite.of_basis B
    let C : Module.Basis (Fin D.q) Ω (A.Vgen (.inr τ)) := (bO τ).dualBasis.map (Module.evalEquiv Ω _).symm
    have hC : ∀ v k, C.repr v k = bO τ k v := fun v k => by
      simp [C]
    obtain ⟨C', hC'⟩ : ∃ C' : Module.Basis (Fin D.q) Ω' (A'.Vgen (.inr τ)), ∀ k, (C' k : A'.Li) = j (C k) :=
      a.exists_basis (.inr τ) C
    refine ⟨C'.dualBasis, fun k v v' hv => ?_⟩
    have e : v' = ∑ m, i (bO τ m v) • C' m := Subtype.ext (by
      rw [hv]
      conv_lhs => rw [← C.sum_repr v]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, a.2.2.2.1.1, hC', hC])
    rw [e, Module.Basis.dualBasis_apply, C'.repr_sum_self]
  choose bO' hO using key
  exact ⟨bW', bO', hW, hO⟩
end HodgeOver
end GlobalTheory.CompanionTheory.Ar.PB
