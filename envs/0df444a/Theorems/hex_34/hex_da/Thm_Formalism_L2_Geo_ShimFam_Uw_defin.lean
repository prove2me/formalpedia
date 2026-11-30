-- Prove2me | Theorems.hex_34.hex_da.Thm_Formalism_L2_Geo_ShimFam_Uw_defin
-- name    : Formalism.L2.Geo.ShimFam.Uw_defin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:48:16.301023+00:00
-- url     : https://prove2.me/theorems/34dae403-a8a8-4a03-9968-1f0eb79977fb
-- title:
--   Shim Fam: Uw defin
-- statement:
--   The Shim Fam construction uses the Uw defin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/LevPrPrime.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/LevPrPrime.lean#L34-L40

import Definitions.hex_25.hex_25.Def_Formalism_LocalToGlobal_LatticeGeometry_CompNe
import Definitions.hex_a7.hex_6c.Def_Formalism_LocalToGlobal_LatticeGeometry_InstAddCommSemigroupWt
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2 Formalism.L2.Geo
open Formalism.L2.Geo.ShimFam
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type} (F : ShimFam D G Lev)

theorem Formalism.L2.Geo.ShimFam.Uw_defin : (datW D F.κg D.R.m).Defin := by sorry
