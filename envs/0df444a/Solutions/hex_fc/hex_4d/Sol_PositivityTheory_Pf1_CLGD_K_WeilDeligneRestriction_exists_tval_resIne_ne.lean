-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.WeilDeligneRestriction.exists_tval_resIne_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:16:53.570817+00:00
-- url     : https://prove2.me/submissions/a8f5e07a-5504-4df8-8a83-dca3a5d322e2

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_07.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_WeilDeligneRestriction
import Theorems.hex_44.hex_c8.Thm_GlobalTheory_WeilDeligne_compactSpace_Ine
import Theorems.hex_01.hex_5a.Thm_PositivityTheory_Pf1_CLGD_K_WeilDeligneRestriction_mem_Ine_of_resG
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
namespace GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
section Tame
variable {t t' : Ine (F := E) A →* Multiplicative ℤ_[l]}
end Tame
end GlobalTheory.WeilDeligne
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory.WeilDeligne PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.WeilDeligneRestriction
variable {E E' Ω : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field Ω]
  [Algebra E E'] [Algebra E Ω] [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω]
  {A : ValuationSubring Ω}
theorem solution {l : ℕ} [Fact l.Prime] {t : Ine (F := E) A →* Multiplicative ℤ_[l]} (ht : IsTameChar t) :
    ∃ σ : Ine (F := E') A, tval t (resIne E A σ) ≠ 0 := by
  classical
  let bQ := Module.finBasis ℚ E'
  let K : IntermediateField E Ω := IntermediateField.adjoin E (Set.range fun i => algebraMap E' Ω (bQ i))
  have : Algebra.IsAlgebraic E Ω := IsAlgClosure.isAlgebraic
  have : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let U : Subgroup (Ine (F := E) A) := K.fixingSubgroup.comap (Ine (F := E) A).subtype
  have hU : IsOpen (U : Set (Ine (F := E) A)) :=
    (IntermediateField.fixingSubgroup_isOpen K).preimage continuous_subtype_val
  obtain ⟨σ, hσ, hne⟩ := ht.exists_tval_ne_zero hU
  have hσ' : (σ : G E Ω) ∈ K.fixingSubgroup := hσ
  have hb : ∀ i, (σ : G E Ω) (algebraMap E' Ω (bQ i)) = algebraMap E' Ω (bQ i) := fun i =>
    (IntermediateField.mem_fixingSubgroup_iff K _).mp hσ' _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap E Ω).injective).mp inferInstance
  have hfix : ∀ y : E', (σ : G E Ω) (algebraMap E' Ω y) = algebraMap E' Ω y := by
    intro y
    rw [← bQ.sum_repr y, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_rat_smul, map_rat_smul, hb]
  let τ : G E' Ω := { (σ : G E Ω).toRingEquiv with commutes' := hfix }
  have hτ : resG E τ = (σ : G E Ω) := AlgEquiv.ext fun _ => rfl
  have hτI : τ ∈ Ine (F := E') A := mem_Ine_of_resG (by rw [hτ]; exact σ.2)
  refine ⟨⟨τ, hτI⟩, ?_⟩
  have e : resIne E A ⟨τ, hτI⟩ = σ := Subtype.ext hτ
  rw [e]
  exact hne
