-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_Dl0_le_1b7c2059fe80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:05.127922+00:00
-- url     : https://prove2.me/submissions/7eda9315-36ec-4d2d-ad89-aeb2096f43a0

import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_cb.hex_2e.Thm_Formalism_L2_G_Model_rowAct_inv_left
import Theorems.hex_d6.hex_b3.Thm_Formalism_L2_G_Model_toNat_antitone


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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {O Kf : Type} [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] [CharZero Kf]
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (m : ℕ) (lam : Fin (m + 1) → ℤ) (Λ : Submodule O (Fin (m + 1) → Kf)) (hΛ : IsLattice O Λ) :
    Dl0 O m lam Λ ≤ (dualWeyl Kf (m + 1) (m + 1) (nuOf lam)).restrictScalars O := by
  unfold Dl0
  split_ifs with hanti
  · obtain ⟨g, hg, rfl⟩ := hΛ
    refine (iInf_le _ g).trans ((iInf_le _ ⟨hg, rfl⟩).trans ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w0, hw0, hw0x⟩ := hx
    have hnu : Antitone (nuOf lam) := toNat_antitone lam hanti
    have h1 : (mapAlgHom (Algebra.ofId O Kf)).toLinearMap w0 ∈ dualWeyl Kf (m + 1) (m + 1) (nuOf lam) :=
      dualWeylMap O Kf (algebraMap O Kf) _ _ _ w0 (weylLeDual O _ _ le_rfl _ hnu hw0)
    have h2 : x = rowAct Kf g⁻¹ (rowAct Kf g x) := by
      rw [rowAct_inv_left Kf _ _ g hg]
    have h3 : x ∈ dualWeyl Kf (m + 1) (m + 1) (nuOf lam) := by
      rw [h2]
      refine dualWeylRowStable Kf _ _ _ g⁻¹ _ ?_
      have : rowAct Kf g x = (mapAlgHom (Algebra.ofId O Kf)).toLinearMap w0 := hw0x.symm
      rw [this]; exact h1
    exact (dualWeyl Kf (m + 1) (m + 1) (nuOf lam)).smul_mem _ h3
  · exact bot_le
end Formalism.BasicNotions.Examples₂.NZ
