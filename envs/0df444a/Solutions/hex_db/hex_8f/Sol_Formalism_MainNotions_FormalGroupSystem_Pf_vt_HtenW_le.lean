-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vt_HtenW_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:54:22.885082+00:00
-- url     : https://prove2.me/submissions/7f13c401-329a-4c5d-a081-42b07d639656

import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
import Definitions.hex_06.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
import Theorems.hex_14.hex_6b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vt_deltaLTw_le
import Theorems.hex_e5.hex_d8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lowest_invariant_le_delta
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_29.hex_62.Thm_Formalism_MainNotions_G_LatticeSystems_la_extO_G
import Theorems.hex_e0.hex_6a.Thm_Formalism_MainNotions_G_LatticeSystems_la_nablaLTw_le
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (P : Places p O Kf) (v : Fin P.nV) (Lv : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v))
    (hLv : IsLattice (P.W v) Lv) :
    ∀ z ∈ HtenW O (P.lam0 v) (fun s => extO O (P.ι v) (P.σ v) s.val Lv), z ∈ Vsp Kf (P.lam0 v) := by
  obtain ⟨g, hg, rfl⟩ := hLv
  have hle : HtenW O (P.lam0 v) (fun s => extO O (P.ι v) (P.σ v) s.val (colSpan (P.W v) g)) ≤
      (Vsp Kf (P.lam0 v)).restrictScalars O := by
    unfold HtenW tensorLat
    rw [Submodule.span_le]
    rintro _ ⟨F, hF, rfl⟩
    apply Submodule.subset_span
    refine ⟨F, fun s => ?_, rfl⟩
    have hanti := kp_lamAt_antitone (P.lam0 v) (P.dom v) s
    beta_reduce
    rw [if_pos hanti]
    have h1 := hF s
    beta_reduce at h1
    have e : extO O (P.ι v) (P.σ v) s.val (colSpan (P.W v) g) = colSpan O (la_tw (P.ι v) (P.σ v) s.val g) :=
      la_extO_G (vt_G P) v s.val g
    rw [e] at h1
    have hd := la_tw_det (P.ι v) (P.σ v) s.val g hg
    exact la_nablaLTw_le _ _ _ hd _ (vt_deltaLTw_le O Kf _ _ hanti _ (lowest_invariant_le_delta _ _ hanti _ hd h1))
  exact fun z hz => hle hz
end Formalism.MainNotions.FormalGroupSystem.Pf
