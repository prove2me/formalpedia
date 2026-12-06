-- Prove2me | solution 1 for GlobalTheory.FrameSpanLat.inf_span_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:17.650849+00:00
-- url     : https://prove2.me/submissions/49462ecd-d295-49c6-81b9-9140f5e097c2

import Mathlib
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_db.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrbitLatticesInfFrameSpanEq
import Theorems.hex_fb.hex_cf.Thm_GlobalTheory_FrameSpanLat_fix_span
import Theorems.hex_b2.hex_97.Thm_GlobalTheory_FrameSpanLat_le_of_loc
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
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameSpanLat
variable {D : D7}
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS), Based Z FP (Tu D u) (Tu D u') F F' → (∀ p, (FP p).RelG (LocNG.theta (Z.M p))) → ∀ Λ₀ : LV D, Submodule.IsLattice D.host.E Λ₀ → ∀ Λ : LV D, Submodule.IsLattice D.host.E Λ → (∀ p, ∃ h ∈ (FP p).UW0, LocNG.img h (lattice₂ D Z.M p Λ₀) = lattice₂ D Z.M p Λ) → Λ ⊓ toO (VS D) (Xplus F ⊔ Xplus F') = Λ₀ ⊓ toO (VS D) (Xplus F ⊔ Xplus F') := by
  intro D X Y u u' F F' w _ _ Z FP hB hR Λ₀ h0 Λ h1 hloc
  apply le_antisymm
  · refine le_inf (le_of_loc Z Λ₀ h0 _ fun z hz p => ?_) inf_le_right
    obtain ⟨g, hg, himg⟩ := hloc p
    have hfix : g (baseChange₂ D p z) = baseChange₂ D p z := fix_span F F' Z FP hB hR p hg hz.2
    have hm : baseChange₂ D p z ∈ lattice₂ D Z.M p Λ := Submodule.subset_span ⟨z, hz.1, rfl⟩
    rw [← himg] at hm
    obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.1 hm
    have : g y = g (baseChange₂ D p z) := by rw [hfix]; exact hyz
    rw [g.injective this] at hy
    exact hy
  · refine le_inf (le_of_loc Z Λ h1 _ fun z hz p => ?_) inf_le_right
    obtain ⟨g, hg, himg⟩ := hloc p
    have hfix : g (baseChange₂ D p z) = baseChange₂ D p z := fix_span F F' Z FP hB hR p hg hz.2
    have hm : baseChange₂ D p z ∈ lattice₂ D Z.M p Λ₀ := Submodule.subset_span ⟨z, hz.1, rfl⟩
    rw [← himg, ← hfix]
    exact Submodule.mem_map_of_mem hm
