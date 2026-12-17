-- Prove2me | solution 1 for GlobalTheory.FlagDescent.subsingleton_primeSpectrum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:44:44.122905+00:00
-- url     : https://prove2.me/submissions/548730a5-bca0-457e-b73f-1ce6e34a4bff

import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_fd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointNumberFieldModel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_66.hex_a1.Thm_GlobalTheory_ArcPoint_mem_of_pow_mem
import Theorems.hex_9a.hex_0e.Thm_GlobalTheory_Ex_ArcLift_mem_of_pow_mem
import Theorems.hex_5b.hex_ca.Thm_GlobalTheory_Ex_ExtModel_mem_of_pow_mem
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ShFam.Pad AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagDescent
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.FlagDescent
theorem _root_.solution {R : Type} [CommRing R] (h : ∀ x : R, IsUnit x ∨ IsNilpotent x) :
    Subsingleton (PrimeSpectrum R) := by
  constructor
  intro P Q
  ext x
  rcases h x with hx | ⟨n, hn⟩
  · exact ⟨fun hm => absurd (Ideal.eq_top_of_isUnit_mem _ hm hx) P.2.ne_top,
      fun hm => absurd (Ideal.eq_top_of_isUnit_mem _ hm hx) Q.2.ne_top⟩
  · have hP : x ∈ P.asIdeal := P.2.mem_of_pow_mem n (by rw [hn]; exact zero_mem _)
    have hQ : x ∈ Q.asIdeal := Q.2.mem_of_pow_mem n (by rw [hn]; exact zero_mem _)
    exact ⟨fun _ => hQ, fun _ => hP⟩
end GlobalTheory.FlagDescent
