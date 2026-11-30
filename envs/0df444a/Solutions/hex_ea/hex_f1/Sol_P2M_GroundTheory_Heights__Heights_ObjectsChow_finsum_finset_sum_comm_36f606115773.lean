-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_finsum_finset_sum_comm_36f606115773
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:38.71523+00:00
-- url     : https://prove2.me/submissions/eb47c958-8d99-407c-92db-266a47d40a58

import Mathlib
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_f5.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeGeoNum
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ac.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PObjectsVertPartEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial NumberField VerticalPartMultiplicity
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk)
namespace GroundTheory.Heights₂.Heights.ObjectsChow
theorem _root_.solution {α β : Type*} (T : Finset α) (g : β → α → ℝ)
    (h : ∀ a ∈ T, (Function.support fun b => g b a).Finite) :
    ∑ᶠ b, ∑ a ∈ T, g b a = ∑ a ∈ T, ∑ᶠ b, g b a := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have h' : ∀ a' ∈ T, (Function.support fun b => g b a').Finite :=
      fun a' h'' => h a' (Finset.mem_insert_of_mem h'')
    simp_rw [Finset.sum_insert ha]
    rw [finsum_add_distrib (h a (Finset.mem_insert_self _ _)), ih h']
    refine (T.finite_toSet.biUnion fun a' h'' => h' a' h'').subset ?_
    intro b hb
    obtain ⟨a', ha', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact Set.mem_biUnion ha' hne
end GroundTheory.Heights₂.Heights.ObjectsChow
