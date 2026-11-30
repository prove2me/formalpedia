-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.eq_zero_of_mem_E1_of_nsmul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:50:20.1117+00:00
-- url     : https://prove2.me/submissions/88a7bdd5-918c-4268-90c9-9846fca24234

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
import Theorems.hex_1c.hex_e9.Thm_GroundTheory_Arith_Abelian_E1_nsmul_bijective
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing GroundTheory.LocalField.FormalGroup
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [(W.map (algebraMap 𝒪 K)).IsElliptic] [DecidableEq K]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℕ} (hn : IsUnit (n : 𝒪))
    {P : (W.map (algebraMap 𝒪 K)).toAffine.Point} (hP : P ∈ E1 K W) (hnP : n • P = 0) : P = 0 := by
  have h := (E1_nsmul_bijective K W hn).1 (a₁ := ⟨P, hP⟩) (a₂ := 0) (by
    apply Subtype.ext
    simp [hnP])
  simpa using congrArg Subtype.val h
end GroundTheory.Arith.Abelian
