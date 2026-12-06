-- Prove2me | Theorems.hex_31.hex_9c.Thm_UpperTheory_V_Ws_Bl_adU_val
-- name    : UpperTheory.V.Ws.Bl.adU_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:13:44.660626+00:00
-- url     : https://prove2.me/theorems/319c86b7-607a-5588-8584-871c2575ae3d
-- title:
--   Bl: ad U val
-- statement:
--   The Bl construction uses the ad U val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/BlockMatrixPlaces/BlockDiagonalOrdinaryGSpRep.lean#L151-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/BlockMatrixPlaces/BlockDiagonalOrdinaryGSpRep.lean#L151-L151

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_BlockDiagonalOrdinaryGSpRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Bl
variable {R : Type} [CommRing R]
variable {Γ : Type} [Group Γ]

theorem UpperTheory.V.Ws.Bl.adU_val {r : Γ →* M4 R} (h : BG r) (g : Γ) (Y : uM R) : (adU h g Y).1 = r g * Y.1 * r g⁻¹ := by sorry
