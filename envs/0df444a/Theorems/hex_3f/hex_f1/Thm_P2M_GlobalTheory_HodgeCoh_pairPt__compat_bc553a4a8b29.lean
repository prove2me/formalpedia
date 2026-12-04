-- Prove2me | Theorems.hex_3f.hex_f1.Thm_P2M_GlobalTheory_HodgeCoh_pairPt__compat_bc553a4a8b29
-- name    : P2M_GlobalTheory_HodgeCoh_pairPt__compat_bc553a4a8b29
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:49:14.853764+00:00
-- url     : https://prove2.me/theorems/3ff13625-dd3d-544b-9582-ea89abd70804
-- title:
--   P2 M Global Theory Hodge Coh pair Pt  compat bc553a4a8b29: P2 M Global Theory Hodge Coh pair Pt  compat bc553a4a8b29
-- statement:
--   The P2 M Global Theory Hodge Coh pair Pt  compat bc553a4a8b29 construction uses the P2 M Global Theory Hodge Coh pair Pt  compat bc553a4a8b29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapSecEq.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapSecEq.lean#L93-L97

import Mathlib
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_34.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapSecEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X X' : Scheme.{0}}
variable {s : X ⟶ Sp k} {s' : X' ⟶ Sp k} {f : X' ⟶ X}

theorem P2M_GlobalTheory_HodgeCoh_pairPt__compat_bc553a4a8b29 (hf : f ≫ s = s') (q : ℕ) (p : (Pair f)ᵒᵖ)
    (x : (OmF (OPt s) q).obj ((pairPtX hf).G.obj p)) :
    (omMor (pairPtX' hf) q).τ p (((OmF (OPt s) q).map ((pairPtθ hf).app p)).hom x) =
      (omMor (pairPtX hf) q).τ p x := by sorry

alias «GlobalTheory».«HodgeCoh».«pairPtθ_compat» := P2M_GlobalTheory_HodgeCoh_pairPt__compat_bc553a4a8b29
