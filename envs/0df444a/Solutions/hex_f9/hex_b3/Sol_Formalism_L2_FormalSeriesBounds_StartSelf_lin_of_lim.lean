-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.StartSelf.lin_of_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:58:04.822158+00:00
-- url     : https://prove2.me/submissions/60cbfb36-35ce-40d0-b209-fd49a08729f8

import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_31.hex_f9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallMain
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_c7.hex_8c.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_mul
import Theorems.hex_fc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_unique
import Theorems.hex_2a.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_unique
import Theorems.hex_6b.hex_3b.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_linAct_tends
import Theorems.hex_f6.hex_b8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_tends_pow_one
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0 RowTiePProj
open Formalism.L2.FormalSeriesBounds.StartSelf
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd d : ℕ}
namespace Formalism.L2.FormalSeriesBounds.StartSelf
theorem _root_.solution (Y : FBChart C V O dd) {I0 : Type} [Fintype I0] (p : SelfData Y d I0) (M : ℕ → O) (ε : O)
    (hε1 : ∀ a, V.MM (p.em a ε - 1)) (t : ZMod d → C) (ht : ∀ a, Tends V (fun n => p.em a (M n)) (t a))
    (φ : Pt C 1 dd) (hT : ∀ i, TendsS V (fun n => Y.B.A.act (M n * ε ^ V.l ^ n) i) (φ i)) (c : I0) :
    linAct φ (p.e c) = t (p.ty0 c) • p.e c := by
  funext i
  have L := linAct_tends hT (p.e c) i
  have eq : (fun n => linAct (Y.B.A.act (M n * ε ^ V.l ^ n)) (p.e c) i) =
      fun n => p.em (p.ty0 c) (M n) * p.em (p.ty0 c) ε ^ V.l ^ n * p.e c i := funext fun n => by
    rw [p.e_eig, map_mul, map_pow]; rfl
  rw [eq] at L
  have R := ((ht (p.ty0 c)).mul (tends_pow_one (hε1 (p.ty0 c)))).mul (tends_const (V := V) (p.e c i))
  rw [mul_one] at R
  exact L.unique R
end Formalism.L2.FormalSeriesBounds.StartSelf
