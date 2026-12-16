-- Prove2me | Theorems.hex_29.hex_1d.Thm_GlobalTheory_TwU_SeamEmb_seamHom_injective
-- name    : GlobalTheory.TwU.SeamEmb.seamHom_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:05:02.228208+00:00
-- url     : https://prove2.me/theorems/291de5bc-16e3-543f-9e17-c77e421be213
-- title:
--   Seam Emb: seam Hom injective
-- statement:
--   The Seam Emb construction uses the seam Hom injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComplexCoordinatesColumnFieldIdentification.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComplexCoordinatesColumnFieldIdentification.lean#L19-L25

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

theorem GlobalTheory.TwU.SeamEmb.seamHom_injective {a b : ℕ} : Function.Injective (seamHom s (a := a) (b := b)) := by sorry
