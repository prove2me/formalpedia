-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_BaseChange_of_found_48917a3cb7d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:13:02.319918+00:00
-- url     : https://prove2.me/submissions/8d9dd873-ed26-4ce7-a649-6a847cb16bf0

import Mathlib
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_5a.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_BaseChangeMinimal
import Definitions.hex_3b.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsBaseChangeRelabel
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFContracted
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_e4.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_BaseChange
import Theorems.hex_6f.hex_41.Thm_P2M_GroundTheory_Heights__Heights_Targets_BaseChange_isProjVarF_of_mem_minimalPrimes_1dbecebb43e7
import Theorems.hex_f8.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiProjPrime_iff_45652a79ccb6
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_a5.hex_60.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomogIdeal_map_e1ed5f7bf88c
import Theorems.hex_50.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Numbers_agree_of_existsUnique_8ddc383997a3
import Theorems.hex_e2.hex_46.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Objects_isMultiProjPrime_iff_a67b98d88a86
import Theorems.hex_57.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_Targets_BaseChangeMin_ringKrullDim_quotient_le_of_minimalPrimes_2c44173413af
import Theorems.hex_28.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUnique_of_found_2d171972a414
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver)
noncomputable section
universe u u' v w
open BaseChange
namespace GroundTheory.Heights₂.Heights.Targets
namespace BaseChange
theorem _root_.solution (hN : IntNumIsFieldIntersection.Statement.{u})
    (hUq : FieldNumbers.IntNumUnique.Statement.{u}) (hBase : FieldNumbers.IntNumBase.Statement.{u})
    (hN' : IntNumIsFieldIntersection.Statement.{u'})
    (hUq' : FieldNumbers.IntNumUnique.Statement.{u'})
    (hBase' : FieldNumbers.IntNumBase.Statement.{u'})
    (hBC : FieldNumbers.IntNumBaseChange.Statement.{u, u'}) (hAs : IntNumAssoc.Statement.{u'})
    (F : Type u) (F' : Type u') [Field F] [Field F'] [Algebra F F'] {K : Type} [Fintype K]
    (ι : K → Type) [∀ k, Fintype (ι k)] : ReciprocityTheory.ChartRestriction.G.AI.I1.BaseChangeStatement F F' ι := by
  classical
  intro I I' hI hI' V n L hV
  have hEU := ExistsUnique.of_found hN hUq hBase F ι
  have hEU' := ExistsUnique.of_found hN' hUq' hBase' F' ι
  have := hV.1.1
  set J := V.map (MvPolynomial.map (algebraMap F F')) with hJdef
  have hmin : ∀ W ∈ J.minimalPrimes, IsProjVarF W n :=
    fun W hW => isProjVarF_of_mem_minimalPrimes hV hW
  have hVo : NumbersDVR.IsMultiProjPrime V := (Objects.isMultiProjPrime_iff V).mpr hV.1
  have hJ : NumbersDVR.IsMultiHomogIdeal J := FieldNumbers.isMultiHomogIdeal_map hVo.multiHomog
  have hdim : ringKrullDim (MRingOver F' ι ⧸ J) < ((n + 1 + Fintype.card K : ℕ) : WithBot ℕ∞) := by
    refine lt_of_le_of_lt (BaseChangeMin.ringKrullDim_quotient_le_of_minimalPrimes _
      (N := ((n + Fintype.card K : ℕ) : WithBot ℕ∞)) fun Z hZ => (hmin Z hZ).2.le) ?_
    exact_mod_cast (show n + Fintype.card K < n + 1 + Fintype.card K by omega)
  rw [Numbers.agree_of_existsUnique hN hEU I hI V n L hV, ← (hBC.1 F F' K ι V).2 n L,
    hAs F' K ι n J hJ hdim L]
  unfold NumbersDVR.cycEval
  rw [finsum_mem_def]
  refine finsum_congr fun W => ?_
  unfold idealCycle
  by_cases hW : W ∈ J.minimalPrimes
  · have : W.IsPrime := hW.1.1
    have hWv := hmin W hW
    rw [dif_pos ⟨hW, (Objects.isMultiProjPrime_iff W).mpr hWv.1 |>.relevant⟩,
      Set.indicator_of_mem hW, Numbers.agree_of_existsUnique hN' hEU' I' hI' W n L hWv]
    simp only [ReciprocityTheory.ChartRestriction.G.Geo.multAt, dif_pos this]
    rfl
  · rw [dif_neg (fun h => hW h.1), Set.indicator_of_notMem hW]
    simp
end BaseChange
end GroundTheory.Heights₂.Heights.Targets
