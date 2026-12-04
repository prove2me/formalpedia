-- Prove2me | solution 1 for Formalism.L2.G.ServJoint.val2AllAtR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:13:35.732343+00:00
-- url     : https://prove2.me/submissions/374df947-06e3-4172-9110-6e6797b06b40

import Definitions.hex_d6.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices
import Definitions.hex_5a.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VAddEqVw
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Theorems.hex_38.hex_db.Thm_Formalism_L2_G_ServJoint_perToVal2
import Theorems.hex_a7.hex_30.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_used_muAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
namespace Formalism.L2.G.ServJoint
theorem _root_.solution : SecondLevelValuationAtRestricted := by
  intro D L B hB hcut h u Nu hNu z
  have hμ := hB.mu (D.plEq.symm z)
  rw [Equiv.apply_symm_apply] at hμ
  have h2 : ∀ μ, D.what₂.muAt (D.plEq.symm z) = μ → ∀ φ ∈ L.NuLat u, ∀ F ∈ (D.what₂.Mtilde μ).carrier, F ∈ D.what₂.V0 μ →
      ∃ y : D.what₂.LL, D.what₂.embLL y = D.what₂.perCol u μ (D.jN u φ) F ∧
        (y = 0 ∨ ((⌊ur D (D.plEq.symm z) (L.sg u (D.plEq.symm z))⌋ : ℤ) : ℝ) ≤ (vAdd (D.plEq (D.plEq.symm z)) y : ℝ)) := by
    rintro μ rfl
    exact h u (D.plEq.symm z)
  have h3 := perToVal2 D B hB u (B.S1.μ z) (hcut _ (hμ ▸ used_muAt D (D.plEq.symm z))) z ((⌊ur D (D.plEq.symm z) (L.sg u (D.plEq.symm z))⌋ : ℤ) : ℝ) (Nu : Set _)
    (fun x hx F hF1 hF0 => by
      have h4 := h2 _ hμ _ (hNu x hx) F hF1 hF0
      rw [Equiv.apply_symm_apply] at h4
      exact h4)
  rw [Submodule.span_eq] at h3
  exact h3
end Formalism.L2.G.ServJoint
