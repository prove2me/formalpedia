-- Prove2me | Theorems.hex_22.hex_01.Thm_GlobalTheory_ThK_cuspidalSpectrumGL_of_KP
-- name    : GlobalTheory.ThK.cuspidalSpectrumGL_of_KP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:13:24.422505+00:00
-- url     : https://prove2.me/theorems/2201efea-0948-542d-93e7-79ead4dbe2da
-- title:
--   Th K: cuspidal Spectrum GL of KP
-- statement:
--   The Th K construction uses the cuspidal Spectrum GL of KP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KpImpliesCuspidalSpectrumGL.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KpImpliesCuspidalSpectrumGL.lean#L7-L8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_03.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KpImpliesCuspidalSpectrumGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK

theorem GlobalTheory.ThK.cuspidalSpectrumGL_of_KP : GlobalTheory.ThK.KP → GlobalTheory.Published.CuspidalSpectrumGL := by sorry
