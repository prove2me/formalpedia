-- Prove2me | Theorems.hex_3d.hex_0e.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_sgl__inj_88dd2167d1b3
-- name    : P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_sgl__inj_88dd2167d1b3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:31:43.278727+00:00
-- url     : https://prove2.me/theorems/3d0e655f-b7f0-5121-8031-83115f232960
-- title:
--   P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf sgl  inj 88dd2167d1b3: P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf sgl  inj 88dd2167d1b3
-- statement:
--   The P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf sgl  inj 88dd2167d1b3 construction uses the P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf sgl  inj 88dd2167d1b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L65-L74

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

theorem P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_sgl__inj_88dd2167d1b3 (F : Shv R) {U : Scheme.{0}} {x y : Sec F U}
    (h : Sec.map (sglι F) x = Sec.map (sglι F) y) : x = y := by sorry

alias «LateralTheory».«EtaleFoundations».«GenIsoSurjPf».«sglι_inj» := P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_sgl__inj_88dd2167d1b3
