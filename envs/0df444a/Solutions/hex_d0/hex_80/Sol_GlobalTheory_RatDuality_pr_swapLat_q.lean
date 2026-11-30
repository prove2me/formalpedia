-- Prove2me | solution 1 for GlobalTheory.RatDuality.pr_swapLat_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:19:56.269192+00:00
-- url     : https://prove2.me/submissions/46289b94-892c-4544-b27d-5bd0a08682ac

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFree
import Definitions.hex_55.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinIsoDualLatticeOfLocalTateDualityStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDualityStatement
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvIsoOfLocalTateDualityStatement
import Definitions.hex_57.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLocalDualityOfLocalTateDuality
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
noncomputable section
open GlobalTheory GlobalTheory.RatDuality
variable {O G VT VT' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
    [Group G] [TopologicalSpace G]
    [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT]
    [ContinuousSMul O VT]
    [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT']
    [ContinuousSMul O VT']
namespace GlobalTheory.RatDuality
theorem _root_.solution (D : LatData O G VT VT') (hc : ContAction D.ρT)
    (inv' : H2 (twist D.ε (Formalism.NG.KO O)) →ₗ[O] Formalism.NG.KO O) (y : H1 D.ρT')
    (t : H1 (swapLat D hc inv').ρTl') :
    (swapLat D hc inv').pr ((swapLat D hc inv').q y) t =
      inv' (mapH2 (twist D.ε (FractionRing O)) (twist D.ε (Formalism.NG.KO O)) (toKO O) toKO_cont
        (toKO_equiv D.ε) (cupProductH1H1 D.ρT' D.ρT (twist D.ε (FractionRing O)) D.bT.flip
          (D.contbT.comp continuous_swap) (fun g x f => D.eqT g f x) hc y
          ((swapLat D hc inv').j' t))) := by
  induction y using Submodule.Quotient.induction_on with
  | H y =>
  induction t using Submodule.Quotient.induction_on with
  | H t => rfl
end GlobalTheory.RatDuality
