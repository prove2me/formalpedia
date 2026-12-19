-- Prove2me | solution 1 for GlobalTheory.HenQ.Basic.isClopen_KGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:54:15.911482+00:00
-- url     : https://prove2.me/submissions/ccd5e814-cb02-448b-be57-af2c0af6c144

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries
import Theorems.hex_f1.hex_41.Thm_GlobalTheory_HenQ_Basic_mem_KGL_iff
import Theorems.hex_a6.hex_b8.Thm_GlobalTheory_HenQ_Basic_isClopen_KGL_entries
import Theorems.hex_f9.hex_2e.Thm_GlobalTheory_HenQ_Basic_isClopen_KGL_inv_entries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GroundTheory.Automorphic UpperTheory.V.Af
open GlobalTheory.CuspRep (GA Af Ad pFin pLoc)
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Basic
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.HenQ.Basic
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) :
    IsClopen {g : GA K n | locAt w g ∈ GlobalTheory.LFun.KGL w n} := by
  have : {g : GA K n | locAt w g ∈ GlobalTheory.LFun.KGL w n} =
      {g : GA K n | ∀ i j, (locAt w g).val i j ∈ Formalism.UG.Ov K w} ∩
        {g : GA K n | ∀ i j, ((locAt w g)⁻¹).val i j ∈ Formalism.UG.Ov K w} := by
    ext g; exact mem_KGL_iff w _
  rw [this]
  exact (isClopen_KGL_entries w).inter (isClopen_KGL_inv_entries w)
end GlobalTheory.HenQ.Basic
