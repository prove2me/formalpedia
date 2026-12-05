-- Prove2me | Theorems.hex_44.hex_23.Thm_GlobalTheory_CompanionTheory_GE_KerSupp_toImage_surjective
-- name    : GlobalTheory.CompanionTheory.GE.KerSupp.toImage_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T21:00:58.209591+00:00
-- url     : https://prove2.me/theorems/4423a65e-088e-5808-947c-29dcca4c983e
-- title:
--   Ker Supp: to Image surjective
-- statement:
--   The Ker Supp construction uses the to Image surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardClosedSystemAuxiliary.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardClosedSystemAuxiliary.lean#L25-L31

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_ec.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardClosedSystemAuxiliary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.KerSupp

theorem GlobalTheory.CompanionTheory.GE.KerSupp.toImage_surjective {Y X : Scheme.{0}} (f : Y ⟶ X) [IsProper f] : Surjective f.toImage := by sorry
