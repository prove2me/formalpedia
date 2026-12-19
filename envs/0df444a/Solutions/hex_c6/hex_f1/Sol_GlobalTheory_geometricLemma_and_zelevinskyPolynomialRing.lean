-- Prove2me | solution 1 for GlobalTheory.geometricLemma_and_zelevinskyPolynomialRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T09:49:26.609136+00:00
-- url     : https://prove2.me/submissions/301e46b4-2f19-4dc3-97b0-6203fc80bbf0

import Mathlib
import Definitions.hex_34.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeometricLemmaOfFiltration
import Definitions.hex_1c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskyGrothendieckPolynomialRingOfSegments
import Definitions.hex_4f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BzfinHolds
import Definitions.hex_08.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricLemmaFiltrationUnconditional
import Definitions.hex_b0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentRepresentation
import Definitions.hex_4d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrothendieckRingPolynomialOutright
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricLemmaAndZelevinskyPolynomialRing
import Theorems.hex_c6.hex_c3.Thm_GlobalTheory_Laid_bzfin_holds
import Theorems.hex_31.hex_72.Thm_GlobalTheory_geometricLemmaFiltration_unconditional
import Theorems.hex_c9.hex_cb.Thm_GlobalTheory_geometricLemma_of_filtration
import Theorems.hex_17.hex_f0.Thm_GlobalTheory_grothendieckRingPolynomial_outright
import Theorems.hex_a3.hex_8a.Thm_GlobalTheory_zelevinskyPolynomialRing_of_parts
import Theorems.hex_b2.hex_9a.Thm_P2M_GlobalTheory_segmentRepresentation__9ca6a73bbf9d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    GlobalTheory.Published.GeometricLemma ∧ GlobalTheory.Published.ZelevinskyPolynomialRing :=
  ⟨GlobalTheory.geometricLemma_of_filtration GlobalTheory.Laid.bzfin_holds
               GlobalTheory.geometricLemmaFiltration_unconditional,
    GlobalTheory.zelevinskyPolynomialRing_of_parts GlobalTheory.Laid.bzfin_holds
      GlobalTheory.segmentRepresentation' GlobalTheory.grothendieckRingPolynomial_outright⟩
end GlobalTheory
