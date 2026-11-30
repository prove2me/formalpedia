-- Prove2me | solution 1 for GlobalTheory.AlgInfChar.exists_joint_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:09:20.902133+00:00
-- url     : https://prove2.me/submissions/d7a7ee77-ded7-4c5c-b3a0-d06187d975e9

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GlobalTheory.AlgInfChar
theorem _root_.solution {ι : Type} (T : ι → Module.End ℂ V) (hT : ∀ i j, T i * T j = T j * T i)
    (W : Submodule ℂ V) (h0 : W ≠ ⊥) (hW : ∀ i, ∀ v ∈ W, T i v ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ c : ι → ℂ, ∀ i, T i v = c i • v := by
  obtain ⟨U, ⟨hU0, hUW, hU⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule ℂ V))
    {U | U ≠ ⊥ ∧ U ≤ W ∧ ∀ i, ∀ v ∈ U, T i v ∈ U} ⟨W, h0, le_rfl, hW⟩
  haveI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU0
  have key : ∀ i, ∃ c : ℂ, ∀ v ∈ U, T i v = c • v := by
    intro i
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((T i).restrict (hU i))
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    have hx1 : T i x = c • (x : V) := congrArg Subtype.val hx.apply_eq_smul
    refine ⟨c, ?_⟩
    have h1 : U ⊓ Module.End.eigenspace (T i) c = U := by
      refine (inf_le_left.eq_or_lt).resolve_right (hmin _ ⟨?_, inf_le_left.trans hUW, fun j v hv => ⟨hU j v hv.1, ?_⟩⟩)
      · exact (Submodule.ne_bot_iff _).2 ⟨x, ⟨x.2, Module.End.mem_eigenspace_iff.2 hx1⟩,
          fun h => hx.2 (Subtype.ext h)⟩
      · have h2 := Module.End.mem_eigenspace_iff.1 hv.2
        refine Module.End.mem_eigenspace_iff.2 ?_
        rw [← Module.End.mul_apply, hT, Module.End.mul_apply, h2, map_smul]
    intro v hv
    rw [← h1] at hv
    exact Module.End.mem_eigenspace_iff.1 hv.2
  choose c hc using key
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hU0
  exact ⟨v, hUW hv, hv0, c, fun i => hc i v hv⟩
end GlobalTheory.AlgInfChar
