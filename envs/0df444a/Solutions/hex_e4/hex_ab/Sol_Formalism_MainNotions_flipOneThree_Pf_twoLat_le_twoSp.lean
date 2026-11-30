-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.twoLat_le_twoSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:43:32.437551+00:00
-- url     : https://prove2.me/submissions/6cdb0e4c-5a0a-4a66-a4d6-4514c9d8ca50

import Definitions.hex_82.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DeltaPsiH
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b2.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoLatLeTwoSp
import Theorems.hex_bd.hex_a2.Thm_Formalism_MainNotions_flipOneThree_Pf_letterWt_anti
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ba.hex_3a.Thm_Formalism_MainNotions_G_LatticeSystems_H0_le_twisted_nabla
import Theorems.hex_e0.hex_6a.Thm_Formalism_MainNotions_G_LatticeSystems_la_nablaLTw_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] (m P Q : ℕ)
    (Λ : Submodule O (Fin (m + 1) → Kf)) (hΛ : IsLattice O Λ) :
    ∀ x ∈ twoLat O m P Q Λ, x ∈ twoSp Kf m P Q := by
  obtain ⟨g, hg, hΛg⟩ := hΛ
  have hsub : ∀ b : Bool, ∀ F ∈ H0 O m (letterWt m (if b then P else Q) b) Λ,
      F ∈ dualWeyl Kf (m + 1) (m + 1) (nuOf (letterWt m (if b then P else Q) b)) := by
    intro b F hF
    have hle := H0_le_twisted_nabla (O := O) m _ (letterWt_anti m (if b then P else Q) b) g hg
    rw [← hΛg] at hle
    exact la_nablaLTw_le m _ g hg F (hle hF)
  intro x hx
  unfold twoLat tensorLat at hx
  unfold twoSp tensorLat
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨F, hF, rfl⟩ := hy
    exact Submodule.subset_span ⟨F, fun b => hsub b (F b) (hF b), rfl⟩
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul c y _ hy => exact Submodule.smul_of_tower_mem _ c hy
end Formalism.MainNotions.flipOneThree.Pf
