-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.filV_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:25.0388+00:00
-- url     : https://prove2.me/submissions/44af3c25-8a56-4479-ae7b-3c74249a3bb4

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Theorems.hex_db.hex_51.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_coord_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution (z : V ⊗[Qp] BdR) (hz : ∀ a : ℤ, z ∈ FilV PD (LL := LL) (V := V) a) : z = 0 := by
  obtain ⟨ι, b⟩ : Σ ι : Type, Basis ι Qp V := ⟨_, Basis.ofVectorSpace Qp V⟩
  have key : ∀ i, TensorProduct.equivFinsuppOfBasisLeft b z i = 0 := fun i =>
    PD.Fil_sep _ fun a => coord_mem PD (LL := LL) b a z (hz a) i
  have key2 : TensorProduct.equivFinsuppOfBasisLeft b z = 0 := Finsupp.ext key
  exact (LinearEquiv.map_eq_zero_iff _).mp key2
end Formalism.MainNotions.N.Ln34.CrystallineExponents
