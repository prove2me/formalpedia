-- Prove2me | solution 2 for GlobalTheory.SiegelBand.absDetA_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:43:12.596085+00:00
-- url     : https://prove2.me/submissions/7dcc03f2-1204-4372-a814-98dc453f020b

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_e2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactDetBandSiegelSet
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
theorem solution {E : Type} [Field E] [NumberField E] {a : ℕ} (g : GA E a) :
    absDetA g = (ideleModule E (AdelicGLn.det E a g) : ℝ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
