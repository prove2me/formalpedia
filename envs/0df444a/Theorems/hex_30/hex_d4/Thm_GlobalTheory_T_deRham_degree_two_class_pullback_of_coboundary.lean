-- Prove2me | Theorems.hex_30.hex_d4.Thm_GlobalTheory_T_deRham_degree_two_class_pullback_of_coboundary
-- name    : GlobalTheory.T.deRham_degree_two_class_pullback_of_coboundary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:54:10.048726+00:00
-- url     : https://prove2.me/theorems/30d4cb12-8639-5d79-b78c-7c109583eb75
-- title:
--   T: de Rham degree two class pullback of coboundary
-- statement:
--   The T construction uses the de Rham degree two class pullback of coboundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamDegreeTwoClassPullbackOfCoboundaryStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamDegreeTwoClassPullbackOfCoboundaryStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDegreeTwoClassPullbackOfCoboundary
import Mathlib
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedPre
import Definitions.hex_9c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDegreeTwoClassPullbackOfCoboundaryStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.deRham_degree_two_class_pullback_of_coboundary : ∀ (D D' : Data) (Λ : Lift D) (Λ' : Lift D') (σ : D.R →+* D'.R) (φ : D'.X ⟶ D.X) (φ₀ : D'.X₀ ⟶ D.X₀) (hφ : φ ≫ D.s = D'.s ≫ spMap σ) (m : IsMor D.κ D.t D'.κ D'.t σ φ₀) (θ : pairSnd φ ⋙ Λ.L ⟶ (pairB Λ' φ m).G), (∀ (p : (Pair φ)ᵒᵖ) a, (θ.app p).φ (Λ.e (Opposite.op p.unop.1.2) a) = Λ'.e (Opposite.op p.unop.1.1) (GlobalTheory.CechDR.secPull D.s D'.s p.unop a)) → ∀ (k : (KK D.κ D.t).Z2) (k' : (KK D'.κ D'.t).Z2) (w : cechDeRhamTotalCocyclesTwo (OAff D.s)) (w' : cechDeRhamTotalCocyclesTwo (OAff D'.s)), Λ.Res2 (((KK D.κ D.t).resMap Λ.L).p2 k.1) w.1 → Λ'.Res2 (((KK D'.κ D'.t).resMap Λ'.L).p2 k'.1) w'.1 → ∀ g, ((KK D'.κ D'.t).res (pairFst φ ⋙ Λ'.L)).D1 g = ((pairB Λ' φ m).pre θ).p2 k.1 - ((KK D'.κ D'.t).resMap (pairFst φ ⋙ Λ'.L)).p2 k'.1 → IsPull2 hφ (Hyp2.mk _ w) (Hyp2.mk _ w') := by sorry
