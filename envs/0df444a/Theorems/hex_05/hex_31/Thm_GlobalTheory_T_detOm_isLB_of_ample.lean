-- Prove2me | Theorems.hex_05.hex_31.Thm_GlobalTheory_T_detOm_isLB_of_ample
-- name    : GlobalTheory.T.detOm_isLB_of_ample
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:54:30.883531+00:00
-- url     : https://prove2.me/theorems/05315ade-ec36-5a77-a2a5-e9d616fcd3b3
-- title:
--   T: det Om is LB of ample
-- statement:
--   The T construction uses the det Om is LB of ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetOmIsLBOfAmpleStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetOmIsLBOfAmpleStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOmIsLBOfAmple
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOmIsLBOfAmpleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.detOm_isLB_of_ample : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (m : ℕ) (BD : GlobalTheory.EffCartierData Y.X), GlobalTheory.IsAmpleLB (polOf Y m BD) → (GlobalTheory.FlagMod.detOm Y).IsLB := by sorry
