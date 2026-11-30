-- Prove2me | Theorems.hex_3c.hex_21.Thm_LateralTheory_EtaleFoundations_GenIsoSurjPf_etale_tensor_pairing_sections_locally_finite_sums
-- name    : LateralTheory.EtaleFoundations.GenIsoSurjPf.etale_tensor_pairing_sections_locally_finite_sums
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:32:25.247922+00:00
-- url     : https://prove2.me/theorems/3c2188ea-e19b-4e64-a009-8c650d7cd1ab
-- title:
--   Gen Iso Surj Pf: etale tensor pairing sections locally finite sums
-- statement:
--   The Gen Iso Surj Pf construction uses the etale tensor pairing sections locally finite sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L139-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L139-L143

import Definitions.hex_1c.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorMapIsIsoOfInjSurj
import Definitions.hex_56.hex_59.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingSectionsLocallyFiniteSums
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
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.GenIsoSurjPf.etale_tensor_pairing_sections_locally_finite_sums : LateralTheory.EtaleFoundations.EtaleTensorPairingSectionsLocallyFiniteSums := by sorry
