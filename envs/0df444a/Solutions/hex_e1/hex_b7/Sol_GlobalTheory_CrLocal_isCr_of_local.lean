-- Prove2me | solution 1 for GlobalTheory.CrLocal.isCr_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:04.984712+00:00
-- url     : https://prove2.me/submissions/bce0f213-0991-4b0e-8bc7-a90c9e407667

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_c1.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmProd
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_f5.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsCrOfFinset
import Theorems.hex_e8.hex_ed.Thm_GlobalTheory_CrLocal_qcont_map
import Theorems.hex_bd.hex_b9.Thm_GlobalTheory_CrLocal_qcont_colRep
import Theorems.hex_10.hex_eb.Thm_GlobalTheory_CrLocal_cr_sub
import Theorems.hex_c9.hex_40.Thm_GlobalTheory_CrLocal_exists_cr_of_finset
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.CrLocal
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
variable [IsTopologicalGroup G] {φ : G →* GQ l}
namespace GlobalTheory.CrLocal
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l) (hφ : IsOpenEmbedding φ) {B : Type} [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] (ρ : G →* GL (Fin 3) B), (∀ i j, QCont l fun g => (ρ g : Matrix (Fin 3) (Fin 3) B) i j) → (∀ (B' : Type) [CommRing B'] [IsLocalRing B'] [Algebra ℚ_[l] B'] [Module.Finite ℚ_[l] B'] [Algebra B B'] [IsScalarTower ℚ_[l] B B'], IsCr φ (colRep ((Matrix.GeneralLinearGroup.map (algebraMap B B')).comp ρ))) → IsCr φ (colRep ρ) := by
  intro l _ G _ _ _ φ hφ B _ _ _ ρ hc h
  haveI : IsArtinianRing B := IsArtinianRing.of_finite ℚ_[l] B
  haveI : Fintype (MaximalSpectrum B) := Fintype.ofFinite _
  obtain ⟨W, _, _, _, σ, f, h1, h2, h3, h4⟩ := exists_cr_of_finset hφ (resCoef ℚ_[l] (colRep ρ))
    (fun m : MaximalSpectrum B => {v | ∀ i, algebraMap B (Localization.AtPrime m.asIdeal) (v i) = 0})
    (fun m => by
      let a : B →ₗ[ℚ_[l]] Localization.AtPrime m.asIdeal :=
        (IsScalarTower.toAlgHom ℚ_[l] B (Localization.AtPrime m.asIdeal)).toLinearMap
      haveI : Module.Finite ℚ_[l] (Localization.AtPrime m.asIdeal) :=
        Module.Finite.of_surjective a (IsArtinianRing.localization_surjective m.asIdeal.primeCompl _)
      refine ⟨Fin 3 → Localization.AtPrime m.asIdeal, inferInstance, inferInstance, inferInstance,
        resCoef ℚ_[l] (colRep ((Matrix.GeneralLinearGroup.map
          (algebraMap B (Localization.AtPrime m.asIdeal))).comp ρ)), a.compLeft (Fin 3),
        qcont_colRep _ fun i j => qcont_map a (hc i j), h _, fun g x => ?_, fun x hx i => congrFun hx i⟩
      ext k
      exact RingHom.map_mulVec (algebraMap B (Localization.AtPrime m.asIdeal)) _ x k) Finset.univ
  refine cr_sub hφ (resCoef ℚ_[l] (colRep ρ)) σ (qcont_colRep ρ hc) h1 f h3 ?_ h2
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext i
  exact eq_zero_of_localization _ fun J hJ => h4 x hx ⟨J, hJ⟩ (Finset.mem_univ _) i
end GlobalTheory.CrLocal
