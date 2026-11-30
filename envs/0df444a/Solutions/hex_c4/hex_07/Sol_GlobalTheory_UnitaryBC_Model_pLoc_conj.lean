-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.Model.pLoc_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:01:11.039351+00:00
-- url     : https://prove2.me/submissions/b33f025f-2a2e-4fc8-a85b-1602953914d4

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_44.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__InfOfIsBaseChange_9978331559b55c47
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2d.hex_f3.Thm_GlobalTheory_CuspRep_eq_conjSrc
import Theorems.hex_ce.hex_44.Thm_GlobalTheory_CuspRep_pLoc_conjFin
import Theorems.hex_7a.hex_5f.Thm_GlobalTheory_Mem_Chr_continuous_of_valued_eq
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.UnitaryBC.Model
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (s : w.adicCompletion E →+* w.adicCompletion E)
    (hs : ∀ x : E, s (algebraMap E _ x) = algebraMap E _ (IsCMField.complexConj E x))
    (hv : ∀ x, Valued.v (s x) = Valued.v x) (y : Af E) :
    pLoc E w (conjFin (IsCMField.complexConj E).toRingEquiv y) = s (pLoc E w y) := by
  have key : ∀ (u : HeightOneSpectrum (𝓞 E)) (_ : w = u) (φ : u.adicCompletion E →+* w.adicCompletion E),
      Continuous φ → (∀ x : E, φ (algebraMap E _ x) = algebraMap E _ (IsCMField.complexConj E x)) →
      φ (pLoc E u y) = s (pLoc E w y) := by
    rintro u rfl φ hφ h
    exact congrFun ((HeightOneSpectrum.denseRange_algebraMap E w).equalizer hφ
      (GlobalTheory.Mem.Chr.continuous_of_valued_eq (w.valuedAdicCompletion_surjective E) s hv)
      (funext fun x => (h x).trans (hs x).symm)) _
  rw [pLoc_conjFin]
  refine key _ (eq_conjSrc fun x => ?_) _ (conjLoc_spec _ w).1 (conjLoc_spec _ w).2.1
  exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _).symm.trans
    ((congrArg Valued.v (hs x).symm).trans ((hv _).trans (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _)))
end GlobalTheory.UnitaryBC.Model
