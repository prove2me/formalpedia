-- Prove2me | solution 1 for GlobalTheory.AdIsom.frameSt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:02:14.74163+00:00
-- url     : https://prove2.me/submissions/3bc67940-467e-494d-9893-08d61e051c24

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_cc.hex_36.Thm_GlobalTheory_AdIsom_dualL_eq
import Theorems.hex_3b.hex_e9.Thm_GlobalTheory_AdIsom_eq_idem
import Theorems.hex_a1.hex_9c.Thm_GlobalTheory_AdIsom_exists_orth_basis
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_StdFrames_exists_base
import Theorems.hex_0c.hex_a2.Thm_GlobalTheory_StdFrames_isFrame_lat
import Theorems.hex_b7.hex_35.Thm_GlobalTheory_StdFrames_isSD_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
theorem solution (D : D7) : FrameSt D := by
  constructor
  · intro V N
    obtain ⟨β, hβ⟩ := exists_base V
    obtain ⟨c, hc⟩ := isSD_one hβ
    rw [one_pow] at hc
    exact ⟨β, _, 0, by rw [pow_zero]; exact hc⟩
  · intro V Λ N c hΛ hN h1 h2 S hS be h
    obtain ⟨β, e, -, h3⟩ := exists_orth_basis hΛ hS be h
    refine ⟨β, ⟨c, e ▸ isFrame_lat β, dualL_eq hΛ, pow_pos hN c, h1, h2⟩, fun w hw e he => ?_⟩
    rw [eq_idem he, h3 w hw]
