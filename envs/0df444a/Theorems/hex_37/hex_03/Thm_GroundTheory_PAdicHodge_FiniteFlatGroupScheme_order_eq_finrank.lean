-- Prove2me | Theorems.hex_37.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_order_eq_finrank
-- name    : GroundTheory.PAdicHodge.FiniteFlatGroupScheme.order_eq_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:09.654829+00:00
-- url     : https://prove2.me/theorems/370320bf-8fbb-4940-9de9-ae14b47758ba
-- title:
--   Finite Flat Group Scheme: order eq finrank
-- statement:
--   The Finite Flat Group Scheme construction uses the order eq finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L74-L76

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
open GroundTheory.PAdicHodge.FiniteFlatGroupScheme
attribute [instance] commRing hopfAlgebra isCocomm finite projective
variable {R : Type u} [CommRing R]

theorem GroundTheory.PAdicHodge.FiniteFlatGroupScheme.order_eq_finrank (G : FiniteFlatGroupScheme.{u, v} R) [Module.Free R G.H]
    (p : PrimeSpectrum R) : G.order p = Module.finrank R G.H := by sorry
