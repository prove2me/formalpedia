-- Prove2me | Theorems.hex_36.hex_fd.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_bind__9bc26d0bc092
-- name    : P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_bind__9bc26d0bc092
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:31:42.878522+00:00
-- url     : https://prove2.me/theorems/36fd67ec-52ae-55d0-96bd-a0d5b0b348a1
-- title:
--   P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc bind  9bc26d0bc092: P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc bind  9bc26d0bc092
-- statement:
--   The P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc bind  9bc26d0bc092 construction uses the P2 M Lateral Theory Etale Foundations Gen Iso Surj Pf loc bind  9bc26d0bc092 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L39-L45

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

theorem P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_bind__9bc26d0bc092 {U : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop}
    (h : Loc U fun V g => Loc V fun W k => P W (k ≫ g)) : Loc U P := by sorry

alias «LateralTheory».«EtaleFoundations».«GenIsoSurjPf».«loc_bind'» := P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_bind__9bc26d0bc092
