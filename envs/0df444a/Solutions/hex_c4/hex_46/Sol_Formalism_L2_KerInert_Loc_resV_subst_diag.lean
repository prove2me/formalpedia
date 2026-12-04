-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.resV_subst_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:09:24.026507+00:00
-- url     : https://prove2.me/submissions/23f3de1e-28f5-4d67-83bd-879fa3c7c196

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_fc.hex_c3.Thm_Formalism_L2_KerInert_Loc_resFam_apply
import Theorems.hex_b9.hex_dc.Thm_Formalism_L2_KerInert_Loc_resFam_off
import Theorems.hex_c8.hex_2a.Thm_Formalism_L2_KerInert_Loc_hasSubst_resFam
import Theorems.hex_8f.hex_bb.Thm_Formalism_L2_KerInert_Loc_resV_eq_subst
import Theorems.hex_b1.hex_f0.Thm_Formalism_L2_KerInert_Loc_resV_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {ι κ R : Type} [CommRing R]
namespace Formalism.L2.KerInert.Loc
theorem _root_.solution [Finite ι] {f : κ → ι} (hf : Function.Injective f) {a : ι → MvPowerSeries ι R}
    (ha : MvPowerSeries.HasSubst a) {a' : κ → MvPowerSeries κ R} (ha' : MvPowerSeries.HasSubst a')
    (h1 : ∀ k, resV f (a (f k)) = a' k) (h0 : ∀ i, (∀ k, f k ≠ i) → resV f (a i) = 0)
    (g : MvPowerSeries ι R) :
    resV f (MvPowerSeries.subst a g) = MvPowerSeries.subst a' (resV f g) := by
  rw [resV_subst hf ha, resV_eq_subst hf g, MvPowerSeries.subst_comp_subst_apply (hasSubst_resFam f) ha']
  congr 1
  funext i
  by_cases hi : ∃ k, f k = i
  · obtain ⟨k, rfl⟩ := hi
    rw [resFam_apply hf, MvPowerSeries.subst_X ha', h1]
  · push_neg at hi
    rw [resFam_off f i hi, h0 i hi, ← MvPowerSeries.coe_substAlgHom ha', map_zero]
end Formalism.L2.KerInert.Loc
