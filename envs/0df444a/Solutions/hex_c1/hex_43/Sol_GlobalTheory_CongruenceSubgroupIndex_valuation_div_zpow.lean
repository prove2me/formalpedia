-- Prove2me | solution 1 for GlobalTheory.CongruenceSubgroupIndex.valuation_div_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:41:01.363356+00:00
-- url     : https://prove2.me/submissions/b272a900-fd15-49f4-8926-a33458c426dc

import Mathlib
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexZpowersSupCongruence
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_SmGL_ord_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.CongruenceSubgroupIndex
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GlobalTheory.CongruenceSubgroupIndex
theorem _root_.solution {x : Kˣ} (hx : GlobalTheory.SmGL.ord K x = 1) (y : Kˣ) :
    valuation K ((y / x ^ GlobalTheory.SmGL.ord K y : Kˣ) : K) = 1 := by
  let o : Kˣ →* Multiplicative ℤ := MonoidHom.mk' (fun z => .ofAdd (GlobalTheory.SmGL.ord K z)) fun a b => by
    rw [GlobalTheory.SmGL.ord_mul, ofAdd_add]
  have h1 : o (y / x ^ GlobalTheory.SmGL.ord K y) = 1 := by
    rw [map_div, map_zpow, show o x = .ofAdd 1 from congrArg Multiplicative.ofAdd hx, ← ofAdd_zsmul,
      smul_eq_mul, mul_one]
    exact div_self' _
  exact GlobalTheory.SmGL.ord_eq_zero_iff.1 (ofAdd_eq_one.1 h1)
end GlobalTheory.CongruenceSubgroupIndex
