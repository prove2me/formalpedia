-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc.dvd_of_pow_sub_one_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:53:55.314008+00:00
-- url     : https://prove2.me/submissions/c588cdff-77ca-41ae-b792-f4de3cff9d17

import Mathlib
import Definitions.hex_1a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOneStatement
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroupStatement
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_02.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CyclicCMExtension
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8e.hex_fe.Thm_GlobalTheory_HeckeGal_IsLAdicOf_pow_eq_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CyclicCMExtension PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
theorem _root_.solution {q m : ℕ} (hq : 1 < q) (hm : 0 < m) :
    ∀ k : ℕ, q ^ m - 1 ∣ q ^ k - 1 → m ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h
    by_cases hk : k < m
    · have h1 : q ^ k < q ^ m := Nat.pow_lt_pow_right hq hk
      have h2 := Nat.one_le_pow k q (by omega)
      have hlt : q ^ k - 1 < q ^ m - 1 := by omega
      have h0 : q ^ k - 1 = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
      have hk1 : q ^ k = 1 := by omega
      rcases Nat.pow_eq_one.1 hk1 with hq1 | hk0
      · omega
      · rw [hk0]; exact dvd_zero m
    · push Not at hk
      have h1 : q ^ k = q ^ (k - m) * q ^ m := by rw [← pow_add, Nat.sub_add_cancel hk]
      have h2 := Nat.one_le_pow (k - m) q (by omega)
      have h3 := Nat.one_le_pow m q (by omega)
      have h4 : q ^ (k - m) ≤ q ^ (k - m) * q ^ m := Nat.le_mul_of_pos_right _ h3
      have h5 : q ^ (k - m) * (q ^ m - 1) = q ^ (k - m) * q ^ m - q ^ (k - m) := Nat.mul_sub_one _ _
      have key : q ^ k - 1 = q ^ (k - m) * (q ^ m - 1) + (q ^ (k - m) - 1) := by
        rw [h1, h5]; omega
      have hd : q ^ m - 1 ∣ q ^ (k - m) - 1 := (Nat.dvd_add_right (dvd_mul_left _ _)).1 (key ▸ h)
      have := Nat.dvd_add (ih (k - m) (by omega) hd) (dvd_refl m)
      rwa [Nat.sub_add_cancel hk] at this
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
