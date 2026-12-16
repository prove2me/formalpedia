-- Prove2me | Theorems.hex_24.hex_d5.Thm_GlobalTheory_TwU_SeamEmb_iE_single
-- name    : GlobalTheory.TwU.SeamEmb.iE_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:08:52.607478+00:00
-- url     : https://prove2.me/theorems/24d551f3-8271-5f0b-94e4-762cc48d9c01
-- title:
--   Seam Emb: i E single
-- statement:
--   The Seam Emb construction uses the i E single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComplexCoordinatesColumnFieldIdentification.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComplexCoordinatesColumnFieldIdentification.lean#L13-L17

import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_d1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexCoordinatesColumnFieldIdentification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.SeamEmb
open Formalism.L2.Ker
variable {D : D7} {X : Fields} (s : Seam D X)

theorem GlobalTheory.TwU.SeamEmb.iE_single {a : ℕ} (j : Fin a) : (fun k => s.iE ((Pi.single j (1 : X.E) : Sp X.E a) k)) = (Pi.single j 1 : Fin a → D.host.E) := by sorry
