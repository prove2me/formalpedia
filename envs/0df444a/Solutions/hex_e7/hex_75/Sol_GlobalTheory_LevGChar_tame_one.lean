-- Prove2me | solution 1 for GlobalTheory.LevGChar.tame_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:33.854481+00:00
-- url     : https://prove2.me/submissions/36b5bec2-3f71-4e2e-8515-f49a38ca8fbe

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
import Theorems.hex_58.hex_bd.Thm_GlobalTheory_LevGChar_i_resRep
import Theorems.hex_af.hex_00.Thm_GlobalTheory_LevGChar_resRep_not_mem
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevGChar
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.LevGChar
theorem _root_.solution {M : Type} [Group M] (s : SplitPlace L) (P : HeightOneSpectrum (𝓞 L)) (hP : s.w = P) (t : 𝓞 L → M)
    (hm : ∀ u u' : 𝓞 L, u ∉ P.asIdeal → u' ∉ P.asIdeal → t (u * u') = t u * t u')
    (hc : ∀ u u' : 𝓞 L, u ∉ P.asIdeal → u - u' ∈ P.asIdeal → t u = t u')
    {z : s.v.adicCompletion (maximalRealSubfield L)} (h : Valued.v (z - 1) < 1) : t (NX.resRep s P z) = 1 := by
  subst hP
  have hz : Valued.v z = 1 := by
    have e : z = 1 + (z - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact h), map_one]
  have hu := i_resRep s z hz
  have h1 : (1 : 𝓞 L) ∉ s.w.asIdeal := fun h1 => s.w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have key : NX.resRep s s.w z - 1 ∈ s.w.asIdeal := by
    show Valued.v (s.i (((NX.resRep s s.w z - 1 : 𝓞 L)) : L)) < 1
    have e : s.i (((NX.resRep s s.w z - 1 : 𝓞 L)) : L) = (s.i (NX.resRep s s.w z : L) - z) + (z - 1) := by
      push_cast; rw [map_sub, map_one]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu h)
  rw [hc _ 1 (resRep_not_mem s s.w z) key]
  have e1 := hm 1 1 h1 h1
  rw [mul_one] at e1
  have e2 : t 1 * t 1 = t 1 * 1 := by rw [mul_one]; exact e1.symm
  exact mul_left_cancel e2
end GlobalTheory.LevGChar
