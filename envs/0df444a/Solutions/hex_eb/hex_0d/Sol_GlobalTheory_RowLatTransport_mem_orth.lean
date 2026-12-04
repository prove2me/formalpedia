-- Prove2me | solution 1 for GlobalTheory.RowLatTransport.mem_orth
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T09:03:08.003478+00:00
-- url     : https://prove2.me/submissions/a5f7f4ef-76f3-4551-bbed-4482e4332201

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Definitions.hex_37.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalUnimodularHolds
import Definitions.hex_4a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticePropertiesTransportByIsometry
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowLatTransport
variable {D : D7}
variable {T : D.host.E} {F0 G' : FlagG (VS D) D.R.rS T} {g : GV D}
theorem solution (hg : g ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hfr : ∀ a, g (F0.fvec a) = G'.fvec a) (v : (VS D).V) :
    v ∈ orth (VS D) F0.X ↔ g v ∈ orth (VS D) G'.X := by
  have he : ∀ a, g (F0.e a) = G'.e a := fun a => by
    simpa [FlagG.fvec] using hfr a.castSucc
  have span_iff : ∀ (f : Fin D.R.rS → (VS D).V) (w : (VS D).V),
      w ∈ orth (VS D) (Submodule.span D.host.E (Set.range f)) ↔ ∀ a, (VS D).hT (f a) w = 0 := by
    intro f w
    simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · intro h a
      exact h _ (Submodule.subset_span ⟨a, rfl⟩)
    · intro h x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h a
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
  rw [FlagG.X, FlagG.X, span_iff, span_iff]
  refine forall_congr' fun a => ?_
  rw [← he a, hg]
