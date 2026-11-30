-- Prove2me | Theorems.hex_03.hex_ca.Thm_P2M_LateralTheory_EtaleFoundations_EtaDelta_bd_zero__2d7b4ed28ad2
-- name    : P2M_LateralTheory_EtaleFoundations_EtaDelta_bd_zero__2d7b4ed28ad2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:13.964973+00:00
-- url     : https://prove2.me/theorems/03cab4da-f6b9-53e9-afb7-de86c31f98fe
-- title:
--   P2 M Lateral Theory Etale Foundations Eta Delta bd zero  2d7b4ed28ad2: P2 M Lateral Theory Etale Foundations Eta Delta bd zero  2d7b4ed28ad2
-- statement:
--   The P2 M Lateral Theory Etale Foundations Eta Delta bd zero  2d7b4ed28ad2 construction uses the P2 M Lateral Theory Etale Foundations Eta Delta bd zero  2d7b4ed28ad2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipEtaDeltaPf.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipEtaDeltaPf.lean#L67-L69

import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_b9.hex_f2.Def_Development_EtaleCohomology_TateTwists_CupflipEtaDeltaPf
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
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EtaDelta
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_EtaDelta_bd_zero__2d7b4ed28ad2 {E : Spc} {U : Scheme.{0}} {G : Type*} [AddCommGroup G] (p : ℕ) (y : Sx E p U) :
    bd (E := E) (U := U) (fun _ _ => (0 : G)) p y = 0 := by sorry

alias «LateralTheory».«EtaleFoundations».«EtaDelta».«bd_zero'» := P2M_LateralTheory_EtaleFoundations_EtaDelta_bd_zero__2d7b4ed28ad2
