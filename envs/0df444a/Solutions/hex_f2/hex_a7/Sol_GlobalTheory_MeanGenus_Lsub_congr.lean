-- Prove2me | solution 1 for GlobalTheory.MeanGenus.Lsub_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:09:34.722+00:00
-- url     : https://prove2.me/submissions/2d4c0c95-b70f-42ac-930f-e73882bb1c80

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRepsOfFinite
import Definitions.hex_8a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameMiddleConjugateUnipotentStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardMiddleLatticesOverGenusLatticeStatement
import Definitions.hex_f4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMean
import Theorems.hex_ed.hex_98.Thm_GlobalTheory_MeanGenus_X_le_orth
import Theorems.hex_fa.hex_99.Thm_GlobalTheory_MeanGenus_mem_Lsub
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_52.hex_2b.Thm_GlobalTheory_LoopC_GluingNum_mem_Lsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MeanGenus
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
namespace GlobalTheory.MeanGenus
theorem _root_.solution {Λ : LatV D} {v v' : (hS D).V} (h : v - v' ∈ F0.X) :
    v ∈ Lsub Λ (lf D F0) ↔ v' ∈ Lsub Λ (lf D F0) := by
  have hX : v - v' ∈ orth (hS D) F0.X := X_le_orth D F0 h
  rw [mem_Lsub D F0, mem_Lsub D F0]
  constructor
  · rintro ⟨hv, l, hl, hlo, hvl⟩
    refine ⟨?_, l, hl, hlo, ?_⟩
    · have := (orth (hS D) F0.X).sub_mem hv hX
      convert this using 1
      abel
    · have := F0.X.sub_mem hvl h
      convert this using 1
      abel
  · rintro ⟨hv, l, hl, hlo, hvl⟩
    refine ⟨?_, l, hl, hlo, ?_⟩
    · have := (orth (hS D) F0.X).add_mem hv hX
      convert this using 1
      abel
    · have := F0.X.add_mem hvl h
      convert this using 1
      abel
end GlobalTheory.MeanGenus
