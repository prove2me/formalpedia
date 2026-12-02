-- Prove2me | Theorems.hex_38.hex_a9.Thm_UpperTheory_V_W_exists_determinantPair_over_algebraicIntegers
-- name    : UpperTheory.V.W.exists_determinantPair_over_algebraicIntegers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:44:30.583445+00:00
-- url     : https://prove2.me/theorems/38a95369-0bbb-54da-a2a8-a0cc79abb2e0
-- title:
--   W: exists determinant Pair over algebraic Integers
-- statement:
--   The W construction uses the exists determinant Pair over algebraic Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/ExistsDeterminantPairOverAlgebraicIntegers.lean#L301-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeilGroupCharacters/ExistsDeterminantPairOverAlgebraicIntegers.lean#L301-L365

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_ce.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_GroupDeterminantExistsUniqueDescentOfInjective
import Definitions.hex_48.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ExistsAlgebraicPointOfGroupDeterminant
import Definitions.hex_89.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoFinite
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_a4.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepApi
import Definitions.hex_6d.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepCont
import Definitions.hex_6b.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_ChiApi
import Definitions.hex_93.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_FormRep
import Definitions.hex_7d.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_PolarIffLam
import Definitions.hex_83.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_StarApi
import Definitions.hex_14.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_OElRep
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_3d.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_QuotientBasisFiniteModule
import Definitions.hex_84.hex_bd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_QuotientBasisFiniteDimensional
import Definitions.hex_a8.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MonicNormLtOne
import Definitions.hex_e3.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ExistsDeterminantPairOverAlgebraicIntegers
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W

theorem UpperTheory.V.W.exists_determinantPair_over_algebraicIntegers :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [Finite (ResidueField O)] [CharP (ResidueField O) l]
      [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] [FaithfulSMul O (PadicAlgCl l)] (n : ℕ) (r : Resid F O n) (B : UniversalOrdinaryDeterminantRing r)
      (ρ : F.G₀ →* GL (Fin n) (PadicAlgCl l)) (ψ : ∀ v, Fin n → F.Gv v →* (PadicAlgCl l)ˣ), (∀ a b, Continuous fun g => mat ρ g a b) →
      (∃ P : GL (Fin n) (PadicAlgCl l), F.IsForm O n ρ P) →
      (∀ i g (c : O), residue O c = r.Dbar.lam i (MonoidAlgebra.single g 1) → ‖(GDet.ofRep (mat ρ)).lam i (MonoidAlgebra.single g 1) - algebraMap O _ c‖ < 1) →
      (∀ u, ∀ g ∈ r.Ip u, ρ g = 1) → (∀ v i g (c : O), residue O c = r.psib v i g → ‖((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l) - algebraMap O _ c‖ < 1) →
      (∀ v i (g : F.mu v), ((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l) = algebraMap O _ (r.th v i g : O)) → (∀ v, HasFlag (ρ.comp (F.φ v)) (ψ v)) →
      ∃! f : B.B →ₐ[O] PadicAlgCl l, B.u.Maps (f : B.B →+* PadicAlgCl l) (GDet.ofRep (mat ρ)) ψ := by sorry
