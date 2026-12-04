-- Prove2me | solution 1 for GlobalTheory.LevGChar.tame_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:29.480748+00:00
-- url     : https://prove2.me/submissions/2a795010-7777-4b64-84e7-d4161cb4df83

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
    {z z' z'' : s.v.adicCompletion (maximalRealSubfield L)} (hz : Valued.v z = 1) (hz' : Valued.v z' = 1)
    (h : Valued.v (z'' - z * z') < 1) :
    t (NX.resRep s P z'') = t (NX.resRep s P z) * t (NX.resRep s P z') := by
  subst hP
  have hzz : Valued.v (z * z') = 1 := by rw [map_mul, hz, hz', one_mul]
  have hz'' : Valued.v z'' = 1 := by
    have e : z'' = z * z' + (z'' - z * z') := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hzz]; exact h), hzz]
  have hu := i_resRep s z hz
  have hu' := i_resRep s z' hz'
  have hw := i_resRep s z'' hz''
  have hle : Valued.v (s.i (NX.resRep s s.w z' : L)) ≤ 1 := s.split_le_one _
  have key : NX.resRep s s.w z'' - NX.resRep s s.w z * NX.resRep s s.w z' ∈ s.w.asIdeal := by
    show Valued.v (s.i (((NX.resRep s s.w z'' - NX.resRep s s.w z * NX.resRep s s.w z' : 𝓞 L)) : L)) < 1
    have e : s.i (((NX.resRep s s.w z'' - NX.resRep s s.w z * NX.resRep s s.w z' : 𝓞 L)) : L) =
        (s.i (NX.resRep s s.w z'' : L) - z'') + (z'' - z * z') -
        ((s.i (NX.resRep s s.w z : L) - z) * s.i (NX.resRep s s.w z' : L) + z * (s.i (NX.resRep s s.w z' : L) - z')) := by
      push_cast; rw [map_sub, map_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hw h)) ?_)
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hle) hu
    · rw [map_mul, hz, one_mul]; exact hu'
  rw [hc _ _ (resRep_not_mem s s.w z'') key, hm _ _ (resRep_not_mem s s.w z) (resRep_not_mem s s.w z')]
end GlobalTheory.LevGChar
