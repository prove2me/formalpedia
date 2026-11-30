-- Prove2me | solution 1 for MassDataIdxSteps.latFree_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:07:33.83216+00:00
-- url     : https://prove2.me/submissions/545e0775-02e4-4dc4-ab86-bf440cd4716c

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOf
import Definitions.hex_c9.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGl
import Definitions.hex_e0.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanTopFamily
import Definitions.hex_a1.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatFreeHolds
import Theorems.hex_04.hex_b6.Thm_MassDataIdxLatFree_fg
import Theorems.hex_01.hex_81.Thm_MassDataIdxLatFree_span_top
import Theorems.hex_ca.hex_44.Thm_MassDataIdxLatFree_exists_gl
import Theorems.hex_c3.hex_0d.Thm_UpperTheory_Reformulated_B_SpanTopFamily_span_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
namespace MassDataIdxSteps
theorem _root_.solution {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) :
    LatFreeP X p θ :=
  MassDataIdxLatFree.exists_gl (OpX X p) (Mlat1 X p θ)
    (MassDataIdxLatFree.fg (OpX X p) (iota1 X p θ) X.B.I.L X.B.I.L_fg)
    (MassDataIdxLatFree.span_top (OpX X p) (iota1 X p θ) X.B.I.L X.B.I.L_span)
end MassDataIdxSteps
