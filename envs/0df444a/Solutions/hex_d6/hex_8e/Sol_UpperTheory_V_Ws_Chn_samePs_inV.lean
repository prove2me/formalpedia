-- Prove2me | solution 1 for UpperTheory.V.Ws.Chn.samePs_inV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:01.974125+00:00
-- url     : https://prove2.me/submissions/69c83993-9997-48fc-a252-69588e9fc540

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_16.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
import Definitions.hex_09.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ChainBetweenPairs
import Theorems.hex_27.hex_46.Thm_UpperTheory_V_Ws_Chn_ps_zero
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_1a.hex_fd.Thm_UpperTheory_V_Ws_Cg_symm
import Theorems.hex_41.hex_c6.Thm_UpperTheory_V_Ws_Cg_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Chn
variable {O Γ k : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [Field k] {Φ : Fr O Γ} {a : O →+* k}
namespace UpperTheory.V.Ws.Chn
theorem _root_.solution {P P' : PD Φ.ι Γ k} (h' : Φ.IsRes a P') (hs' : P'.In nP) (e : P.SamePs P') (hv : Fr.InV P) :
    Fr.InV P' := by
  refine ⟨fun g i j hij hw => ?_, fun v => ⟨hs'.2 v, e.2 v ▸ (hv.2 v).2⟩⟩
  have h0 : P'.r g 2 0 = 0 := (e.1 g).symm.trans (hv.1 g 2 0 (by decide) (by decide))
  have : wt i j ∉ nP ∨ i = 2 ∧ j = 0 ∨ i = 3 ∧ j = 1 := by revert hw; revert i j; decide
  rcases this with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hs'.1 g i j hij h1
  · exact h0
  · exact ps_zero h' hs'.1 h0
end UpperTheory.V.Ws.Chn
