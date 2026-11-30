-- Prove2me | Theorems.hex_13.hex_91.Thm_LateralTheory_E_LeafInj0WPf_leafRelNat
-- name    : LateralTheory.E.LeafInj0WPf.leafRelNat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:25.428982+00:00
-- url     : https://prove2.me/theorems/1391e463-7a59-534b-af25-cafc8cdbbf14
-- title:
--   Leaf Inj0 WPf: leaf Rel Nat
-- statement:
--   The Leaf Inj0 WPf construction uses the leaf Rel Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleStandingHypothesesImplyRestrictionAxiom.lean#L63-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleStandingHypothesesImplyRestrictionAxiom.lean#L63-L63

import Definitions.hex_7c.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafInj0Of
import Definitions.hex_9a.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_EtaleStandingHypothesesImplyRestrictionAxiom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafInj0WPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf

theorem LateralTheory.E.LeafInj0WPf.leafRelNat : LeafRelNat := by sorry
