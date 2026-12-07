-- Prove2me | solution 2 for GlobalTheory.HerrExtUnit.smul_proj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:45:20.420935+00:00
-- url     : https://prove2.me/submissions/38b5e483-c5e1-4795-a125-2b2a023f67e6

import Mathlib
import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_HerrClassFieldOfNorms
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocLatV
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlWcbInjective
import Definitions.hex_8d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation TensorProduct
open GlobalTheory GlobalTheory.HerrExtUnit
theorem solution (S : Sit) {Tp Z : LocLat S.G S.Qp S.LL S.O} (π : LatHom Tp.L Z.L)
    (et : Tp.V) (b : S.O) : b • π.f et = π.f (b • et) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
