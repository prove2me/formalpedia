-- Prove2me | solution 2 for GlobalTheory.Unfold.InnerLoc.sub_sigP_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:37:39.25819+00:00
-- url     : https://prove2.me/submissions/927b10b3-002b-47b3-81fd-ce3ded36303b

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
import Theorems.hex_23.hex_18.Thm_GlobalTheory_Unfold_InnerLoc_mem_orth_of_phiG
import Theorems.hex_38.hex_64.Thm_GlobalTheory_Unfold_InnerLoc_sigP_bcP
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.InnerLoc
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)
namespace GlobalTheory.Unfold.InnerLoc
theorem _root_.solution {T : D.host.E} (G : LFlag (VS D) D.R.rS T) (Λ : LV D) {m : ℕ} (l : Fin m → (VS D).V)
    (c : Fin m → Fin D.R.rS → D.host.E) (hl : ∀ i, l i ∈ Λ)
    (hint : ∀ y ∈ Λ, ∀ i, ∃ o : 𝓞 D.host.E, (o : D.host.E) = ∑ k, c i k * phiG G y k)
    (hphi : ∀ y ∈ Λ, phiG G (∑ i, (∑ k, c i k * phiG G y k) • l i) = phiG G y) :
    ∀ z ∈ lattice₂ D Z.M p Λ, z - sigP Z p G l c z ∈ lattice₂ D Z.M p (Lrep Λ G) := by
  intro z hz
  have hle : lattice₂ D Z.M p Λ ≤ (lattice₂ D Z.M p (Lrep Λ G)).comap
      ((LinearMap.id - sigP Z p G l c).restrictScalars (Z.M p).L.O) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    show baseChange₂ D p y - sigP Z p G l c (baseChange₂ D p y) ∈ lattice₂ D Z.M p (Lrep Λ G)
    rw [sigP_bcP, ← map_sub]
    refine Submodule.subset_span ⟨_, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
    · refine Λ.sub_mem hy (Λ.sum_mem fun i _ => ?_)
      obtain ⟨o, ho⟩ := hint y hy i
      rw [← ho, algebraMap_smul]
      exact Λ.smul_mem o (hl i)
    · show _ ∈ orth (VS D) (Xsp G)
      apply mem_orth_of_phiG
      rw [map_sub, hphi y hy, sub_self]
  exact hle hz
end GlobalTheory.Unfold.InnerLoc
