-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.bkbBoth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:50:18.148646+00:00
-- url     : https://prove2.me/submissions/1d3768f8-2ff2-41ac-9ad2-a3752f964feb

import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_fd.hex_3c.Def_Formalism_WachLatticeTwists_HodgeTateChains_CorrectedHypothesisWConsequences
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_56.hex_9a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocBK
import Theorems.hex_92.hex_5d.Thm_Formalism_RepresentationBoundsCohomology_JT_bkbConv
import Theorems.hex_ae.hex_35.Thm_Formalism_NG_IdempotentNormalFormsRhoFacts_mem_annih
import Theorems.hex_1e.hex_e3.Thm_Formalism_RepresentationBoundsCohomology_JT_mem_annih
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution : StatBKbBoth := by
  intro O _ _ _ A HV HT' HV' _ _ _ _ _ _ _ _ _ _ _ _ _ q j' pr pair HfV HfV' h1 h1' h2 h3 h4
  refine ⟨?_, bkbConv O A HV HT' HV' q j' pr pair HfV HfV' h1 h2 h3 h4⟩
  ext t
  rw [mem_annih]
  constructor
  · intro ht y hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [LinearMap.flip_apply, h3, (h1 a).1 ha _ ht, Submodule.Quotient.mk_zero]
  · intro ht
    show j' t ∈ HfV'
    rw [h1' (j' t)]
    intro a ha
    by_contra hne
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hmem : ((algebraMap O (FractionRing O) ϖ)⁻¹ * (pair a (j' t))⁻¹) • a ∈ HfV :=
      HfV.smul_mem _ ha
    have h0 := ht _ ⟨_, hmem, rfl⟩
    rw [LinearMap.flip_apply, h3, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hne, mul_one, Submodule.Quotient.mk_eq_zero, Submodule.mem_one] at h0
    obtain ⟨y, hy⟩ := h0
    have hϖ0 : algebraMap O (FractionRing O) ϖ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).2 hϖ.ne_zero
    have h5 : algebraMap O (FractionRing O) (ϖ * y) = algebraMap O (FractionRing O) 1 := by
      rw [map_mul, hy, mul_inv_cancel₀ hϖ0, map_one]
    have h6 : ϖ * y = 1 := IsFractionRing.injective O _ h5
    exact hϖ.not_isUnit ⟨⟨ϖ, y, h6, by rw [mul_comm]; exact h6⟩, rfl⟩
end Formalism.RepresentationBoundsCohomology.JT
