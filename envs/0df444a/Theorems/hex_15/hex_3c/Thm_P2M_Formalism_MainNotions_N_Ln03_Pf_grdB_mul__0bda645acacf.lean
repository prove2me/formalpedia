-- Prove2me | Theorems.hex_15.hex_3c.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_grdB_mul__0bda645acacf
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_grdB_mul__0bda645acacf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:06:16.109204+00:00
-- url     : https://prove2.me/theorems/153ccb27-c5af-5bf2-9c3b-4b796a646b57
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf grd B mul  0bda645acacf: P2 M Formalism Main Notions N Ln03 Pf grd B mul  0bda645acacf
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf grd B mul  0bda645acacf construction uses the P2 M Formalism Main Notions N Ln03 Pf grd B mul  0bda645acacf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvDelta.lean#L26-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvDelta.lean#L26-L55

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_f8.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {LL Ks : Type} [Field LL] [CommRing Ks] [Algebra LL Ks]

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_grdB_mul__0bda645acacf (τ : Ks ≃ₐ[LL] Ks) (a : LLˣ) (x y : HahnSeries ℤ Ks) :
    grdB τ a (x * y) = grdB τ a x * grdB τ a y := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«grdB_mul'» := P2M_Formalism_MainNotions_N_Ln03_Pf_grdB_mul__0bda645acacf
