-- Prove2me | solution 1 for GlobalTheory.BKIntDescent.exists_latZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:12:16.919301+00:00
-- url     : https://prove2.me/submissions/554c5194-65be-4758-b30e-c85a3390a98d

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_bc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralDualFunctionalStatement
import Definitions.hex_7c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryModIffForallTraceFormCoboundaryStatement
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlLatticeOfCoefficientLatticeStatement
import Definitions.hex_8c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeRestrictScalarsTraceFormStatement
import Definitions.hex_46.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoAnnihilatorOfIntegralLocalDuality
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_18.hex_61.Thm_GlobalTheory_T_zlLattice_of_coefficientLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.BKIntDescent
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.BKIntDescent
theorem _root_.solution (K : FinExt l) {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
    {O : Type} [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
    [Module O V] [IsScalarTower O LL V] [Module ℤ_[l] V] [IsScalarTower ℤ_[l] ℚ_[l] V]
    (lam : LL →ₗ[ℚ_[l]] ℚ_[l]) (n : ℕ) (e f : Fin n → O)
    (hZ : ∀ z : ℤ_[l], ∃ o : O, algebraMap O LL o = algebraMap ℚ_[l] LL (z : ℚ_[l]))
    (hlam : ∀ o : O, ∃ z : ℤ_[l], lam (algebraMap O LL o) = (z : ℚ_[l]))
    (hrec : ∀ x : LL, x = ∑ i, lam (algebraMap O LL (f i) * x) • algebraMap O LL (e i))
    (ρ : Representation LL ↥(GK K) V) (L : Lattice (O := O) ρ) :
    ∃ LZ : Lattice (O := ℤ_[l]) (GlobalTheory.PstCoeff.resQ ρ), ∀ v, v ∈ LZ.T ↔ v ∈ L.T :=
  GlobalTheory.T.zlLattice_of_coefficientLattice l K LL O V lam n e f hZ hlam hrec ρ L
end GlobalTheory.BKIntDescent
