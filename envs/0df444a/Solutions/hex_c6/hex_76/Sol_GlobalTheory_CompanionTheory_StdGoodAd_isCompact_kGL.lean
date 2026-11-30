-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdGoodAd.isCompact_kGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:19.988389+00:00
-- url     : https://prove2.me/submissions/1ccf70e1-b445-4874-8df3-aeb728bd273b

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_CompanionTheory_StdGoodAd_mem_kGL_fin_iff
import Theorems.hex_be.hex_8a.Thm_GlobalTheory_CompanionTheory_StdGoodAd_re_symm_re
import Theorems.hex_41.hex_3e.Thm_GlobalTheory_CompanionTheory_StdGoodAd_continuous_re
import Theorems.hex_ab.hex_91.Thm_GlobalTheory_CompanionTheory_StdGoodAd_re_mem_kGL
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdGoodAd
variable (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.StdGoodAd
theorem _root_.solution : IsCompact ((adStd K).kGL ι : Set (GL ι 𝔸[K])) := by
  let e := Fintype.equivFin ι
  have h : ((adStd K).kGL ι : Set (GL ι 𝔸[K])) =
      re 𝔸[K] e.symm '' (maxCompact (K := K) (n := Fintype.card ι) :
        Set (AdelicGLn.AdelicGL K (Fintype.card ι))) := by
    ext g
    constructor
    · intro hg
      exact ⟨re 𝔸[K] e g, mem_kGL_fin_iff.1 (re_mem_kGL _ e hg), re_symm_re e g⟩
    · rintro ⟨x, hx, rfl⟩
      exact re_mem_kGL _ e.symm (mem_kGL_fin_iff.2 hx)
  rw [h]
  exact isCompact_maxCompact.image (continuous_re e.symm)
end GlobalTheory.CompanionTheory.StdGoodAd
