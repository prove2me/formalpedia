-- Prove2me | Theorems.hex_3f.hex_7d.Thm_Formalism_L2_Geo_geoFl_inter
-- name    : Formalism.L2.Geo.geoFl_inter
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:31:49.549153+00:00
-- url     : https://prove2.me/theorems/3f7d0b8d-6ab4-53db-8c9a-03aecf9956be
-- title:
--   Geo: geo Fl inter
-- statement:
--   The Geo construction uses the geo Fl inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/Inhabited.lean#L308-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/Inhabited.lean#L308-L318

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_d4.hex_53.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsB
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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

theorem Formalism.L2.Geo.geoFl_inter (F : Type) [Field F] [NumberField F] [StarRing F] (Tau : Type) [Fintype Tau] (N : ℕ)
    (lam : Tau → Fin N → ℤ) :
    (((geoDegenerate F Tau).inter N (fun _ => lam) : ℤ) : ℝ) =
      (by classical exact Formalism.DegreeFormula.flagDeg Tau N (fun τ i => (lam τ i : ℝ))) := by sorry
