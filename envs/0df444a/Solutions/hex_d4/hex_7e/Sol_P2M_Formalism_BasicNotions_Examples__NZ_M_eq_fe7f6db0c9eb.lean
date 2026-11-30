-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_M_eq_fe7f6db0c9eb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:46:36.814525+00:00
-- url     : https://prove2.me/submissions/ebfc6515-f86c-4bf7-802a-49fceb2f9b5b

import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Definitions.hex_8a.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevK
import Theorems.hex_06.hex_5d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Fb_mem_74259d5e6499
import Theorems.hex_7d.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_integral_79f05557786e
import Theorems.hex_bd.hex_0f.Thm_Formalism_MainNotions_G_Inhab_mem_funMod
import Theorems.hex_58.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gOf_spec_4388913bbb95


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0) (C : Type) [Fintype C] [DecidableEq C]
variable (v0 : Fin P.nV)
include v0
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : Submodule.span (gatC P hp C).O (Set.range (Fb P hp C)) = (gatC P hp C).M := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact Fb_mem P hp C v0 c
  · intro F hF
    choose o ho using value_standardTuple_integral P hp C v0 F hF
    have hFeq : F = ∑ c, o c • Fb P hp C c := by
      funext c' L
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single c']
      · have hF' := (Formalism.MainNotions.G.Inhab.mem_funMod (levB P hp) P.HtupW (F c')).mp (hF c' (Set.mem_univ c'))
        show F c' L = o c' • (if c' = c' then valE P hp L else 0)
        rw [if_pos rfl]
        unfold valE
        split_ifs with hL
        · have h1 := hF'.2.2 (gOf P hp L hL) (standardTuple P)
          rw [gOf_spec] at h1
          rw [h1, ho, LinearMap.map_smul_of_tower, smul_comm, ← algebraMap_smul Kf (o c')]
        · rw [hF'.2.1 L hL, smul_zero]
      · intro c _ hc
        show o c • (if c' = c then valE P hp L else 0) = 0
        rw [if_neg (Ne.symm hc), smul_zero]
      · intro h; exact absurd (Finset.mem_univ c') h
    rw [hFeq]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
end Formalism.BasicNotions.Examples₂.NZ
