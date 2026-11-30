-- Prove2me | Theorems.hex_13.hex_9e.Thm_LateralTheory_E_LeafVanBStalkPf_cov_of_pts
-- name    : LateralTheory.E.LeafVanBStalkPf.cov_of_pts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:49:31.152657+00:00
-- url     : https://prove2.me/theorems/139e3ece-2365-554f-8cfd-b65b671ecfef
-- title:
--   Leaf Van BStalk Pf: cov of pts
-- statement:
--   The Leaf Van BStalk Pf construction uses the cov of pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanBStalkPf.lean#L85-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanBStalkPf.lean#L85-L97

import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf
import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanBStalkPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafVanBPf
attribute [instance] SHSys.cat SHSys.filt

theorem LateralTheory.E.LeafVanBStalkPf.cov_of_pts {B W : Scheme.{0}} (q : ℕ) (i : ℤ) (ι : W ⟶ B) (U : B.Etale) (m : ℤ)
    (c : Hrel (ZMod q) (sch.map (prB ι U)) (tw q i) m)
    (h : ∀ x : U.left, ∃ (V : B.Etale) (a : V ⟶ U), x ∈ Set.range a.left ∧ rB q i ι a m c = 0) :
    Cov U (fun _ a => rB q i ι a m c = 0) := by sorry
