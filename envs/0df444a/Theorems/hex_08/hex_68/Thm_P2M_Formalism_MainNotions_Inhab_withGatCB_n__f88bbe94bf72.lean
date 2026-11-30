-- Prove2me | Theorems.hex_08.hex_68.Thm_P2M_Formalism_MainNotions_Inhab_withGatCB_n__f88bbe94bf72
-- name    : P2M_Formalism_MainNotions_Inhab_withGatCB_n__f88bbe94bf72
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:10:10.251408+00:00
-- url     : https://prove2.me/theorems/0868ad57-547c-51e1-ba1d-5dcc05c8bccb
-- title:
--   P2 M Formalism Main Notions Inhab with Gat CB n  f88bbe94bf72: P2 M Formalism Main Notions Inhab with Gat CB n  f88bbe94bf72
-- statement:
--   The P2 M Formalism Main Notions Inhab with Gat CB n  f88bbe94bf72 construction uses the P2 M Formalism Main Notions Inhab with Gat CB n  f88bbe94bf72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraGatC.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraGatC.lean#L106-L108

import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Definitions.hex_4c.hex_46.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGat
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField
variable (D : D7) (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0)
  (rOf : D.what₂.Word → ℕ → ℕ) (eOf : ℕ → ℕ) (bs : D.what₂.Word → ℕ → Set ↥(D.R.Psi))
variable (B : D.what₂.Word → ℕ → Set (HH D))
variable (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))

theorem P2M_Formalism_MainNotions_Inhab_withGatCB_n__f88bbe94bf72 (v) :
    ((withGatCB D h0 rOf eOf B).gat u w h).P.n' v = addOrderOf (hP D (D.what₂.places.resChar w)) := by sorry

alias «Formalism».«MainNotions».«Inhab».«withGatCB_n'» := P2M_Formalism_MainNotions_Inhab_withGatCB_n__f88bbe94bf72
