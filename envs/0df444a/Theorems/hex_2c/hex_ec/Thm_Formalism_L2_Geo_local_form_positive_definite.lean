-- Prove2me | Theorems.hex_2c.hex_ec.Thm_Formalism_L2_Geo_local_form_positive_definite
-- name    : Formalism.L2.Geo.local_form_positive_definite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:31:45.04677+00:00
-- url     : https://prove2.me/theorems/2cecc497-b9f6-5d5b-8dda-ddeca43dedfb
-- title:
--   Geo: local form positive definite
-- statement:
--   The Geo construction uses the local form positive definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/Inhabited.lean#L342-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/Inhabited.lean#L342-L346

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_d4.hex_53.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsB
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
open Formalism Formalism.L2 Formalism.L2.Geo
variable (D : D7)

theorem Formalism.L2.Geo.local_form_positive_definite (r j p : ℕ) {Z : (loc2 D r j p).Mdl} (y : (loc2 D r j p).Pt Z) (n : ℕ)
    (b : Module.Basis (Fin n) ℤ ((loc2 D r j p).Ylat y)) (x : Fin n → ℝ) :
    x ≠ 0 → 0 < ∑ i, ∑ k, x i * x k * (loc2 D r j p).be y (b i) (b k) := by sorry
