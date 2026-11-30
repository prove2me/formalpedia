-- Prove2me | Theorems.hex_3a.hex_84.Thm_P2M_LateralTheory_E_GluePf_empty_pb__3cfe0ce7d821
-- name    : P2M_LateralTheory_E_GluePf_empty_pb__3cfe0ce7d821
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:46.843298+00:00
-- url     : https://prove2.me/theorems/3a84368f-c373-5c50-aa0b-6d24552e2313
-- title:
--   P2 M Lateral Theory E Glue Pf empty pb  3cfe0ce7d821: P2 M Lateral Theory E Glue Pf empty pb  3cfe0ce7d821
-- statement:
--   The P2 M Lateral Theory E Glue Pf empty pb  3cfe0ce7d821 construction uses the P2 M Lateral Theory E Glue Pf empty pb  3cfe0ce7d821 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L54-L62

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf

theorem P2M_LateralTheory_E_GluePf_empty_pb__3cfe0ce7d821 {X : Scheme.{0}} (O1 O2 : X.Opens) (hd : ∀ p, p ∈ O1 → p ∉ O2) :
    IsEmpty ((pullback O1.ι O2.ι : Scheme.{0})) := by sorry

alias «LateralTheory».«E».«GluePf».«empty_pb'» := P2M_LateralTheory_E_GluePf_empty_pb__3cfe0ce7d821
