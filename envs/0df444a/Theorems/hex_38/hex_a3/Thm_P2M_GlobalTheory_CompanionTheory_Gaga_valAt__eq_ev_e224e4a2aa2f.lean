-- Prove2me | Theorems.hex_38.hex_a3.Thm_P2M_GlobalTheory_CompanionTheory_Gaga_valAt__eq_ev_e224e4a2aa2f
-- name    : P2M_GlobalTheory_CompanionTheory_Gaga_valAt__eq_ev_e224e4a2aa2f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:08:30.001418+00:00
-- url     : https://prove2.me/theorems/38a382be-6104-516d-b88a-12bded46063e
-- title:
--   P2 M Global Theory Companion Theory Gaga val At  eq ev e224e4a2aa2f: P2 M Global Theory Companion Theory Gaga val At  eq ev e224e4a2aa2f
-- statement:
--   The P2 M Global Theory Companion Theory Gaga val At  eq ev e224e4a2aa2f construction uses the P2 M Global Theory Companion Theory Gaga val At  eq ev e224e4a2aa2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HolomorphicGluingLocalFunctions.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HolomorphicGluingLocalFunctions.lean#L17-L18

import Definitions.hex_29.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SerreHolomorphicSectionsHolds
import Definitions.hex_a9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactSpacePts
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f5.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HolomorphicGluingLocalFunctions
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gaga
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.ChartGlue
variable {X : Scheme.{0}} {s : X ⟶ Sp ℂ} {D : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Gaga_valAt__eq_ev_e224e4a2aa2f (U : X.Opens) (f : Γ(X, U)) (y : CxPts s (RingHom.id ℂ)) :
    valAt' y.1 U f = ev s (RingHom.id ℂ) U f y := by sorry

alias «GlobalTheory».«CompanionTheory».«Gaga».«valAt'_eq_ev» := P2M_GlobalTheory_CompanionTheory_Gaga_valAt__eq_ev_e224e4a2aa2f
