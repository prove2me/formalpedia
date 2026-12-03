-- Prove2me | Theorems.hex_31.hex_38.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_etale_kummer_chern_cochain_coboundary_vanishes_on_tetrahedra_of_root_localization
-- name    : LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.etale_kummer_chern_cochain_coboundary_vanishes_on_tetrahedra_of_root_localization
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:46.242159+00:00
-- url     : https://prove2.me/theorems/3138b62b-1e54-5bb1-8793-ca69eca8e65a
-- title:
--   Chern Cocycle Face Degeneracy Identities: etale kummer chern cochain coboundary vanishes on tetrahedra of root localization
-- statement:
--   The Chern Cocycle Face Degeneracy Identities construction uses the etale kummer chern cochain coboundary vanishes on tetrahedra of root localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleThird.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleThird.lean#L90-L99

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_60.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleThird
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
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceDegeneracyIdentities
open LateralTheory.EtaleFoundations.FirstChernUniqueness

theorem LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.etale_kummer_chern_cochain_coboundary_vanishes_on_tetrahedra_of_root_localization (hr : LateralTheory.E.ChernClassRootLocalization.LeafRootLoc) : LateralTheory.E.ChernClassExistence.EtaleKummerChernCochainCoboundaryVanishesOnTetrahedra := by sorry
