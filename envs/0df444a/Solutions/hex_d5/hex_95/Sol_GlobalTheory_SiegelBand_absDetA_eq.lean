-- Prove2me | solution 1 for GlobalTheory.SiegelBand.absDetA_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:27:14.357332+00:00
-- url     : https://prove2.me/submissions/df4d5c86-513a-4536-92b3-9f2e9b707697

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_e2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactDetBandSiegelSet
import Theorems.hex_75.hex_2b.Thm_GroundTheory_Automorphic_Reduction_adeleAbs_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped NumberField.AdeleRing
open scoped Pointwise
open GlobalTheory GlobalTheory.SiegelBand
open GroundTheory.Automorphic GroundTheory.Global GroundTheory.Global.IdeleGroup
namespace GlobalTheory.SiegelBand
theorem _root_.solution {E : Type} [Field E] [NumberField E] {a : ℕ} (g : GA E a) :
    absDetA g = (ideleModule E (AdelicGLn.det E a g) : ℝ) := by
  unfold absDetA
  rw [Reduction.adeleAbs_units (K := E)]
  rfl
end GlobalTheory.SiegelBand
