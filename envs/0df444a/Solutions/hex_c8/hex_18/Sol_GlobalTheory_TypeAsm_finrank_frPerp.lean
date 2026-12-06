-- Prove2me | solution 1 for GlobalTheory.TypeAsm.finrank_frPerp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:27:53.052829+00:00
-- url     : https://prove2.me/submissions/5e08f9f4-ed56-42ca-bb76-1c9c31c132cf

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_3e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteQuotientModelExists
import Theorems.hex_a7.hex_25.Thm_GlobalTheory_TypeAsm_ker_frMap
import Theorems.hex_22.hex_3a.Thm_GlobalTheory_TypeAsm_range_frMap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TypeAsm
open Formalism.HermitianLatticeCounting.S6
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ}
theorem solution [FiniteDimensional K V] (F : FlagD H r) :
    Module.finrank K (frPerp F) + (r + 1) = Module.finrank K V := by
  have h := LinearMap.finrank_range_add_finrank_ker (frMap F)
  rw [range_frMap, ker_frMap, finrank_top, Module.finrank_fin_fun] at h
  omega
