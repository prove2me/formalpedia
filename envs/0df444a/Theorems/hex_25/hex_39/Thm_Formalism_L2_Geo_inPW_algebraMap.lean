-- Prove2me | Theorems.hex_25.hex_39.Thm_Formalism_L2_Geo_inPW_algebraMap
-- name    : Formalism.L2.Geo.inPW_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:46:32.881154+00:00
-- url     : https://prove2.me/theorems/25390eeb-21a2-50cf-bd77-9c5d0be058d1
-- title:
--   Geo: in PW algebra Map
-- statement:
--   The Geo construction uses the in PW algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L15-L22

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}

theorem Formalism.L2.Geo.inPW_algebraMap (p : ℕ) [Fact p.Prime] (b : WittVector p (AlgebraicClosure (ZMod p))) :
    InPW p (algebraMap _ (DV.KW p) b) ↔ b.coeff 0 = 0 := by sorry
