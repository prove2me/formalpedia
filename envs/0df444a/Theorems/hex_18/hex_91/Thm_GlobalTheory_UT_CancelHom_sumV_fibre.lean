-- Prove2me | Theorems.hex_18.hex_91.Thm_GlobalTheory_UT_CancelHom_sumV_fibre
-- name    : GlobalTheory.UT.CancelHom.sumV_fibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:11:53.631697+00:00
-- url     : https://prove2.me/theorems/189102db-aa49-5a5a-95f8-bbb2d899a69a
-- title:
--   Cancel Hom: sum V fibre
-- statement:
--   The Cancel Hom construction uses the sum V fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuedConvolutionCancelInjectiveLatticeHom.lean#L26-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuedConvolutionCancelInjectiveLatticeHom.lean#L26-L43

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_7a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffMapDomainMul
import Definitions.hex_bc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedConvolutionCancelInjectiveLatticeHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.CancelHom
variable {F : Type} [Field F] {v : AddValuation F (WithTop ℚ)}

theorem GlobalTheory.UT.CancelHom.sumV_fibre {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (h : X' →+ X) (α : X)
    (f : X' → X → F) {s : F}
    (H : SumV v (fun p : {p : X' × X // h p.1 + p.2 = α} => f p.1.1 p.1.2) s) :
    SumV v (fun χ => f χ (α - h χ)) s := by sorry
