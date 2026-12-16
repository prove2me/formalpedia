-- Prove2me | solution 1 for DifferentiableLines.CellsProj.smooth_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:02:08.509805+00:00
-- url     : https://prove2.me/submissions/610ec7b0-affc-441a-8656-74ab6d280f95

import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellFrameChangeTriangular
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_fb.hex_1e.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_FlagEmbeddingAtlasProjective
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_99.hex_36.Thm_GlobalTheory_Adelic_isStandardSmooth_mvPolynomial
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open Limits
open DifferentiableLines DifferentiableLines.CellsProj
namespace DifferentiableLines.CellsProj
theorem _root_.solution (R σ : Type) [CommRing R] [Finite σ] :
    SmoothOfRelativeDimension (Nat.card σ) (spMap (MvPolynomial.C : R →+* MvPolynomial σ R)) := by
  refine (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Nat.card σ))).2 ?_
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 (GlobalTheory.Adelic.isStandardSmooth_mvPolynomial R σ)
end DifferentiableLines.CellsProj
