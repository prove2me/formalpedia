-- Prove2me | solution 1 for PI.OmLocU.isCompact_latLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:33:31.667866+00:00
-- url     : https://prove2.me/submissions/13444739-04e6-42e6-9037-a828de4aa341

import Mathlib
import Definitions.hex_83.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUniformizerHermitianIdeal
import Definitions.hex_c1.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementA
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Theorems.hex_3b.hex_12.Thm_PI_OmLocU_isCompact_span_range
import Theorems.hex_ea.hex_c8.Thm_PI_OmLocU_ratV_add
import Theorems.hex_54.hex_f5.Thm_PI_OmLocU_ratV_zsmul
import Theorems.hex_37.hex_6c.Thm_PI_OmLocU_ratV_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_79.hex_3a.Thm_PI_VolStabSW_HasDens_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {n : ℕ} (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution
    (hL : ∃ L : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L ∧ (L : Set (Fin n → E)) = Λ) :
    IsCompact (latLoc (E := E) v Λ : Set (Fin n → Fv F v ⊗[F] E)) := by
  obtain ⟨L, hLat, rfl⟩ := hL
  have hfg : (L.restrictScalars ℤ).FG := hLat.fg.restrictScalars
  obtain ⟨s, hs⟩ := hfg
  have e : latLoc (E := E) v (L : Set (Fin n → E)) = Submodule.span (v.adicCompletionIntegers F)
      (Set.range (fun x : s => ratV (F := F) (Fv F v) (x : Fin n → E))) := by
    apply le_antisymm
    · unfold latLoc
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Submodule.span ℤ (s : Set (Fin n → E)) := by
        rw [hs]
        exact hx
      clear hx
      induction hx' using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      | zero =>
        rw [ratV_zero]
        exact Submodule.zero_mem _
      | add y z _ _ hy hz =>
        rw [ratV_add]
        exact Submodule.add_mem _ hy hz
      | smul c y _ hy =>
        rw [ratV_zsmul]
        exact zsmul_mem hy c
    · rw [Submodule.span_le]
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      have hxL : x ∈ L := by
        have : x ∈ L.restrictScalars ℤ := by
          rw [← hs]
          exact Submodule.subset_span hx
        exact this
      exact Submodule.subset_span ⟨x, hxL, rfl⟩
  rw [e]
  exact isCompact_span_range v _
end PI.OmLocU
