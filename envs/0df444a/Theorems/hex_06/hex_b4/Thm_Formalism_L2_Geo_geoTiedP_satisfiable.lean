-- Prove2me | Theorems.hex_06.hex_b4.Thm_Formalism_L2_Geo_geoTiedP_satisfiable
-- name    : Formalism.L2.Geo.geoTiedP_satisfiable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:46:32.956596+00:00
-- url     : https://prove2.me/theorems/06b42bfd-f308-5d06-9b38-73e763c83bd9
-- title:
--   Geo: geo Tied P satisfiable
-- statement:
--   The Geo construction uses the geo Tied P satisfiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L179-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean#L179-L185

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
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
variable (D)

theorem Formalism.L2.Geo.geoTiedP_satisfiable (X0 : DivX D) (KO : Type) [Field KO] [NumberField KO] (eO : 𝓞 KO ≃+* D.what₂.O)
    (kL : KO →+* D.what₂.LL) (kL_eO : ∀ x : 𝓞 KO, kL (x : KO) = D.what₂.OtoLL (eO x))
    (jc : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) (hjc : ComplexEmbeddingsCompatible jc) :
    ∃ X : DivX D, GeoTiedP X (fun _ _ => True) := by sorry
