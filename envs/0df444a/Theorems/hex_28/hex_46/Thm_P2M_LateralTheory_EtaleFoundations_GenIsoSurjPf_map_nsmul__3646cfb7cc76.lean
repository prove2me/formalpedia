-- Prove2me | Theorems.hex_28.hex_46.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_map_nsmul__3646cfb7cc76
-- name    : P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_map_nsmul__3646cfb7cc76
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:54:33.501309+00:00
-- url     : https://prove2.me/theorems/284638c2-e194-5314-806d-daf4d8465d94
-- title:
--   P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf map nsmul  3646cfb7cc76: P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf map nsmul  3646cfb7cc76
-- statement:
--   The P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf map nsmul  3646cfb7cc76 construction uses the P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf map nsmul  3646cfb7cc76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistLocalGenerationAndRootCompatOfPart.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistLocalGenerationAndRootCompatOfPart.lean#L21-L23

import Definitions.hex_56.hex_59.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingSectionsLocallyFiniteSums
import Definitions.hex_5a.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistLocalGenerationAndRootCompatOfPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoSurjPf

theorem P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_map_nsmul__3646cfb7cc76 {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (c : ℕ) (x : Sec F U) :
    Sec.map φ (c • x) = c • Sec.map φ x := by sorry

alias «LateralTheory».«EtaleFoundations».«GenIsoSurjPf».«map_nsmul'» := P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_map_nsmul__3646cfb7cc76
