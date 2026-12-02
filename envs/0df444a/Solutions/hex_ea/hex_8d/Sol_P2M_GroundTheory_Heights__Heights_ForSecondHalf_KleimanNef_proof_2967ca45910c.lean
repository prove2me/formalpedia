-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_proof_2967ca45910c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:19:46.698579+00:00
-- url     : https://prove2.me/submissions/4f899f27-54cb-47fd-9df8-61864e18ed8f

import Mathlib
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_01.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_GeoNum
import Definitions.hex_90.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleFibre
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
import Definitions.hex_6a.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_KleimanNef
import Theorems.hex_d1.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_isMultiProjPrime_map_red_fb70288d95b6
import Theorems.hex_4a.hex_15.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_KleimanNef_charOf_mem_eb2b4ec3db58
import Theorems.hex_cc.hex_10.Thm_P2M_GroundTheory_Heights__Heights_GeoNumTarget_isFieldIntersection_intNum_3925b23cf106
import Theorems.hex_65.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_isMultiHomogIdeal_comap_ce9431048c89
import Theorems.hex_8e.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_red_surjective_6a59d6b0919c
import Theorems.hex_f9.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_ringKrullDim_red_4401860730b6
import Theorems.hex_91.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_charOf_prime_07a7935f986f
import Theorems.hex_21.hex_75.Thm_P2M_GroundTheory_Heights__Heights_geoNumStatement_fcf152c16b56


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
noncomputable section
open KleimanNef
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace KleimanNef
theorem _root_.solution (hF : KH.KleimanNefFStatement) : KH.KleimanNefIntersectionNonneg := by
  classical
  intro K _ ι _ V n a hV hchar hdim hnef
  have : V.IsPrime := hV.1
  set p := charOf V with hpdef
  have : Fact p.Prime := ⟨HilbertSamuel.SemiampleNefAlt.charOf_prime hchar⟩
  have hpV : ((p : ℕ) : MRing ι) ∈ V := charOf_mem V
  let I : IFamily (ZMod p) ι := fun V _ L => NumbersDVR.intNum (ZMod p) V L
  have hI : IsFieldIntersection I := GeoNumTarget.isFieldIntersection_intNum p
  have hGeo := GroundTheory.Heights₂.Heights.geoNumStatement ι p I hI
  have hproj : IsProjVarF (V.map (red p)) n :=
    ⟨isMultiProjPrime_map_red p hV hpV, by rw [ringKrullDim_red p hpV, hdim]⟩
  have hnefF : ∀ j, KH.NefOnF I (V.map (red p)) (a j) := by
    intro j W' hW' hle
    set W := W'.comap (red p) with hWdef
    have hmap : W.map (red p) = W' := Ideal.map_comap_of_surjective _ (red_surjective p) W'
    have hVW : V ≤ W := Ideal.map_le_iff_le_comap.mp hle
    have hpW : ((p : ℕ) : MRing ι) ∈ W := hVW hpV
    have hWm : IsMultiProjPrime W := by
      obtain ⟨⟨hW'p, hW'h, hW'r⟩, -⟩ := hW'
      refine ⟨Ideal.comap_isPrime _ W', isMultiHomogIdeal_comap _ hW'h, fun k => ?_⟩
      obtain ⟨i, hi⟩ := hW'r k
      refine ⟨i, ?_⟩
      rw [hWdef, Ideal.mem_comap, map_X]
      exact hi
    have hdimW : ringKrullDim (MRing ι ⧸ W) = ((1 + Fintype.card K : ℕ) : WithBot ℕ∞) := by
      rw [← ringKrullDim_red p hpW, hmap, hW'.2]
    have hWp : IsProjVarF (W.map (red p)) 1 := by
      rw [hmap]
      exact hW'
    have h := hnef j W hWm hVW hdimW
    rw [hGeo W 1 _ hWm hpW hWp, hmap] at h
    convert h using 2
    funext i
    fin_cases i
    rfl
  have h := hF (ZMod p) K ι I (V.map (red p)) n a hI hproj hnefF
  rw [hGeo V n a hV hpV hproj]
  exact h
end KleimanNef
end GroundTheory.Heights₂.Heights.ForSecondHalf
