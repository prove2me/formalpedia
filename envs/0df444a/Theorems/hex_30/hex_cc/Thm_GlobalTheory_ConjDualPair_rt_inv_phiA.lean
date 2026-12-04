-- Prove2me | Theorems.hex_30.hex_cc.Thm_GlobalTheory_ConjDualPair_rt_inv_phiA
-- name    : GlobalTheory.ConjDualPair.rt_inv_phiA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:38:37.887835+00:00
-- url     : https://prove2.me/theorems/30ccdb37-3634-582b-a7e3-50fda20ee78f
-- title:
--   Conj Dual Pair: rt inv phi A
-- statement:
--   The Conj Dual Pair construction uses the rt inv phi A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspContragredientIsCMConjTwistOfPairedInvTransp.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspContragredientIsCMConjTwistOfPairedInvTransp.lean#L62-L63

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspContragredientIsCMConjTwistOfPairedInvTransp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.ConjDualPair
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}

theorem GlobalTheory.ConjDualPair.rt_inv_phiA (f : Sm L a) : rt L a (phiA L a)⁻¹ (rt L a (phiA L a) f) = f := by sorry
