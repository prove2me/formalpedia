-- Prove2me | solution 2 for GlobalTheory.ShapeSmoothFinite.stShape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:44:13.5245+00:00
-- url     : https://prove2.me/submissions/f6bbe291-1871-4056-b111-5f201445fc01

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_cb.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffMulPolyMemCcMat
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastSide
import Definitions.hex_c9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBiFiniteSubspace
import Definitions.hex_fb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoCoeffShapeSmoothCompactSupport
import Theorems.hex_cb.hex_a5.Thm_GlobalTheory_ShapeSmoothFinite_continuous_matCoord_ujMat
import Theorems.hex_33.hex_ea.Thm_GlobalTheory_ShapeSmoothFinite_mem_ccMat_and_isBiFinite
import Theorems.hex_ee.hex_78.Thm_GlobalTheory_Orb_continuous_of_mem_ccSmooth
import Theorems.hex_cf.hex_8a.Thm_GlobalTheory_Orb_mem_ccSmooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Orb GlobalTheory.PsCo.Pc1
open Formalism.REAL (UJ KG toM)
open GlobalTheory GlobalTheory.ShapeSmoothFinite
namespace GlobalTheory.ShapeSmoothFinite
theorem _root_.solution : GlobalTheory.PsCo.Pc1.StShape := by
  intro n ε d φ hφ
  obtain ⟨h1, h2⟩ := mem_ccMat_and_isBiFinite ε d φ hφ
  exact ⟨h1, h2, continuous_of_mem_ccSmooth (continuous_matCoord_ujMat ε) h1, (mem_ccSmooth.1 h1).1⟩
end GlobalTheory.ShapeSmoothFinite
