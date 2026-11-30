-- Prove2me | solution 1 for GlobalTheory.QuadPlaces.conjSrc_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:44:11.660424+00:00
-- url     : https://prove2.me/submissions/a4842fc5-0263-49f7-a273-0704d0c297a9

import Mathlib
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_51.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOfAbsNormEqSq
import Theorems.hex_2d.hex_f3.Thm_GlobalTheory_CuspRep_eq_conjSrc
import Theorems.hex_c6.hex_15.Thm_GlobalTheory_Mem_Chr_conjPl_iff_comap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.QuadPlaces
namespace GlobalTheory.QuadPlaces
theorem _root_.solution {M : Type} [Field M] [NumberField M] (w : HeightOneSpectrum (𝓞 M)) :
    GlobalTheory.CuspRep.conjSrc (1 : M ≃+* M) w = w := by
  refine (GlobalTheory.CuspRep.eq_conjSrc ?_).symm
  rw [GlobalTheory.Mem.Chr.conjPl_iff_comap]
  ext x
  rfl
end GlobalTheory.QuadPlaces
