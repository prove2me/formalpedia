-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefPlusAmpleDegree_nefOnF_of_nefOnGenericDeg_f1663164e24a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:21:27.491854+00:00
-- url     : https://prove2.me/submissions/a418a194-ba87-4d54-9648-9d9d02364906

import Mathlib
import Definitions.hex_84.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefPlusAmpleDegree
import Definitions.hex_f9.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegAmple
import Definitions.hex_36.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftDegreePolynomial
import Definitions.hex_27.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleGeneric
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_99.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegTwist
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ac.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefPlusAmpleDegree
import Theorems.hex_28.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleGeneric_isArithVar_comap_of_isProjVarF_45340c2a5fca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefPlusAmpleDegree
open Classical
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.NefPlusAmpleDegree
theorem _root_.solution {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P : Ideal (MRing ι)} {b : K → ℤ} (hb : NefOnGenericDeg P b) :
    KH.NefOnF (fun V _ L => NumbersDVR.intNum ℚ V L) (P.map (MvPolynomial.map (Int.castRingHom ℚ))) b := by
  intro W hW hle
  obtain ⟨hWar, hWmap⟩ := NefAmpleGeneric.isArithVar_comap_of_isProjVarF hW
  have hPW : P ≤ W.comap (MvPolynomial.map (Int.castRingHom ℚ)) := Ideal.map_le_iff_le_comap.mp hle
  have h := hb _ hWar hPW
  rw [genDeg, hWmap] at h
  have hL : (fun _ : Fin 1 => b) = ![b] := by
    funext j
    fin_cases j
    rfl
  rw [hL] at h
  exact h
end GroundTheory.Heights₂.Heights.HilbertSamuel.NefPlusAmpleDegree
