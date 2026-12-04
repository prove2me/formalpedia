-- Prove2me | Theorems.hex_10.hex_07.Thm_P2M_GlobalTheory_HodgeCoh_to__pairSecMor_ada0deb0a07a
-- name    : P2M_GlobalTheory_HodgeCoh_to__pairSecMor_ada0deb0a07a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:49:12.208616+00:00
-- url     : https://prove2.me/theorems/10074451-766a-5b36-894d-691c22cbfec4
-- title:
--   P2 M Global Theory Hodge Coh to  pair Sec Mor ada0deb0a07a: P2 M Global Theory Hodge Coh to  pair Sec Mor ada0deb0a07a
-- statement:
--   The P2 M Global Theory Hodge Coh to  pair Sec Mor ada0deb0a07a construction uses the P2 M Global Theory Hodge Coh to  pair Sec Mor ada0deb0a07a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapSecEq.lean#L117-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapSecEq.lean#L117-L123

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

theorem P2M_GlobalTheory_HodgeCoh_to__pairSecMor_ada0deb0a07a (hf : f ≫ s = s') (q : ℕ) (p : (Pair f)ᵒᵖ)
    (x : (affSec s q).obj ((pairSnd f).obj p)) :
    letI := algΓ s
    letI := algΓ s'
    sectionsOn.toΓ (Omega s' q) p.unop.1.1.1 ((pairSecMor hf q).τ p x) =
      (Omega s' q).presheaf.map (homOfLE p.unop.2).op
        ((omegaPull hf q).app p.unop.1.2.1 (sectionsOn.toΓ (Omega s q) p.unop.1.2.1 x)) := by sorry

alias «GlobalTheory».«HodgeCoh».«toΓ_pairSecMor» := P2M_GlobalTheory_HodgeCoh_to__pairSecMor_ada0deb0a07a
