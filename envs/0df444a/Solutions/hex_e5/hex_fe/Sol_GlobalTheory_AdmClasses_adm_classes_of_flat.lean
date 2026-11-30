-- Prove2me | solution 1 for GlobalTheory.AdmClasses.adm_classes_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:14:28.904428+00:00
-- url     : https://prove2.me/submissions/f6da3797-8ead-4bc7-a0a9-36544a72fc1e

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Theorems.hex_39.hex_9b.Thm_GlobalTheory_AdmClasses_exists_pow_smul_eq_zero
import Theorems.hex_40.hex_91.Thm_GlobalTheory_AdmClasses_finite_quot_pow
import Theorems.hex_3d.hex_0d.Thm_GlobalTheory_AdmClasses_admissible_classes_props_of_flat_coefficient
import Theorems.hex_b4.hex_8f.Thm_GlobalTheory_AdmClasses_admissible_of_twist_trivial_tensor
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_AdmClasses_not_isUnit_integers
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.PhiGam GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace GlobalTheory.AdmClasses
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P) (hC : S.Closed) (hA : S.StdAdm)
    {M : Type} [AddCommGroup M] [Module S.O M] [Module.Flat S.O M] (W : Representation S.O S.G M)
    (hW : S.CoefAdm W) : S.Lem0 W := by
  have hcl : ClosedClass (O := S.O) (G := S.G)
      (fun (N : Type) [AddCommGroup N] [Module S.O N] (π : Representation S.O S.G N) => S.admitted π) :=
    { sub := fun f hf hi ha => ((hC _ _ _ _).1 f hf).1 hi ha
      quot := fun f hf hs ha => ((hC _ _ _ _).1 f hf).2 hs ha
      prod := fun ha hb => (hC _ _ _ _).2 ha hb }
  obtain ⟨⟨hD, hV, -⟩, -, -, -, -, -⟩ := (GlobalTheory.LocalIntegers.good_integers l S.LL).1
  have := hD
  have := hV
  have hl : Irreducible S.Γ.lam := S.hyp.1.2.2.2.2.2
  have hfin : ∀ a : ℕ, Finite (S.O ⧸ Ideal.span {S.Γ.lam ^ a}) := fun a => by
    have := (GlobalTheory.LocalIntegers.good_integers l S.LL).2 a
    exact finite_quot_pow hl (not_isUnit_integers l S.LL) a
  have hχ : ∀ a : ℕ, S.admitted (twistRep (Representation.trivial S.O S.G (S.O ⧸ Ideal.span {S.Γ.lam ^ a})) S.Γ.χ₁) :=
    fun a => by
      have := hfin a
      exact admissible_of_twist_trivial_tensor (hA.2 1 le_rfl S.D.one_le_letterBlockLength _)
  intro X _ _ _
  exact admissible_classes_props_of_flat_coefficient hcl hW hχ (fun Y _ _ _ => exists_pow_smul_eq_zero hl Y) X
end GlobalTheory.AdmClasses
