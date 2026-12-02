-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfLinear.gm_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:14:00.594247+00:00
-- url     : https://prove2.me/submissions/708e782b-7d19-44cf-8a04-19f0b0d8d23e

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Definitions.hex_1c.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_MmOfUnitMul
import Theorems.hex_19.hex_57.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_mm_pow_sub
import Theorems.hex_fa.hex_10.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_maximal_of_valuation_ge_one
import Theorems.hex_2d.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_sub
import Theorems.hex_ed.hex_03.Thm_Formalism_L2_FormalSeriesBounds_SelfData_gm_int
import Theorems.hex_2c.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_StartSelf_maximal_of_valuation_ge_one
import Theorems.hex_bc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_mm_add
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.SelfLinear
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
variable {d : ℕ} {I0 : Type} [Fintype I0]
namespace Formalism.L2.FormalSeriesBounds.SelfLinear
theorem _root_.solution (Y : FBChart C V O dd) (p : SelfData Y d I0) (a : ZMod d) (r s : Fin 2) :
    V.MM (p.gm (a + 1) r s - p.gm a r s ^ V.l) := by
  obtain ⟨M, hM⟩ := p.gm_lim 1
  have h0 := hM a r s
  have h1 := hM (a + 1) r s
  rw [Nat.cast_one] at h0 h1
  have e : p.gm (a + 1) r s - p.gm a r s ^ V.l =
      (p.gm (a + 1) r s - p.em (a + 1) (M r s)) + (p.em (a + 1) (M r s) - p.em a (M r s) ^ V.l) -
        (p.gm a r s ^ V.l - p.em a (M r s) ^ V.l) := by ring
  rw [e]
  exact mm_sub (mm_add (maximal_of_valuation_ge_one h1) (p.em_frob a _))
    (mm_pow_sub (SelfData.gm_int Y p a r s) (p.em_int a _) (maximal_of_valuation_ge_one h0))
end Formalism.L2.FormalSeriesBounds.SelfLinear
