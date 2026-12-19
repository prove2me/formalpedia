-- Prove2me | solution 1 for GlobalTheory.TL.irreducible_sub_segment_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T07:54:04.785479+00:00
-- url     : https://prove2.me/submissions/1d1d0e96-c8b6-40ca-9f39-84f3b9f2d202

import Definitions.hex_73.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_IrreducibleSubSegmentProduct
import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_87.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_IrreducibleSubSegmentProductStatement
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ad.hex_9f.Thm_GlobalTheory_CompanionTheory_LkSegUniq_isLSeg_of_dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
namespace _root_.GlobalTheory.TL
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hZ : GlobalTheory.Published.SegmentRepresentation) (Δ : Segment k) {N : ℕ} (hd : ∑ a, (dec Δ a).1 = N) {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth τ) (hi : τ.IsIrreducible) (f : τ.IntertwiningMap (prodIrr (dec Δ) hd)) (hf : Function.Injective f), IsLSeg Δ τ := by
  first | exact @GlobalTheory.CompanionTheory.LkSegUniq.isLSeg_of_dec | exact GlobalTheory.CompanionTheory.LkSegUniq.isLSeg_of_dec
end _root_.GlobalTheory.TL
