-- Prove2me | solution 1 for PositivityTheory.RgJS.LocalizationEmbedding.schur_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:08:12.796432+00:00
-- url     : https://prove2.me/submissions/792c07d1-2ba7-464f-97c4-44909827cfb6

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PaddingMonotonicity_CauchyLocalOfCauchy
import Theorems.hex_c3.hex_85.Thm_PositivityTheory_RgJS_LocalizationEmbedding_jt_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.LocalizationEmbedding
namespace PositivityTheory.RgJS.LocalizationEmbedding
theorem _root_.solution (hS : SchurJT) {n : ℕ} (z : Fin n → ℂˣ) (L : Fin n → ℕ) :
    evalAt (fun i => cU (z i)) (schur fun i => (L i : ℤ)) = conj (evalAt z (schur fun i => (L i : ℤ))) := by
  rw [hS, hS]
  exact jt_conj _ _
end PositivityTheory.RgJS.LocalizationEmbedding
