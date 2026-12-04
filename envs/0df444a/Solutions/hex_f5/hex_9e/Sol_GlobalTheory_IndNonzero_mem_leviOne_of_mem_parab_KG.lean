-- Prove2me | solution 1 for GlobalTheory.IndNonzero.mem_leviOne_of_mem_parab_KG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:08.591846+00:00
-- url     : https://prove2.me/submissions/bc1dab59-9fc3-4455-a8b0-dcba41bb9d0f

import Mathlib
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_64.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProjectionToLeviStatement
import Definitions.hex_af.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousSectionLeviEquivariantStatement
import Definitions.hex_b9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousOfIwasawaContinuousStatement
import Definitions.hex_81.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedFunctionL2PositiveStatement
import Definitions.hex_da.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedModuleNontrivial
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_RealInd_exists_langlands_decomp
import Theorems.hex_69.hex_6b.Thm_GlobalTheory_RealIwasawa_eq_one_of_mul_mem_compact
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.IndNonzero
namespace GlobalTheory.IndNonzero
theorem _root_.solution {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}
    (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i) {p : UJ ε} (hp : p ∈ parab ε W) (hk : p ∈ KG ε) :
    p ∈ leviOne ε W := by
  obtain ⟨u, hu, m, hm, x, t, ht, rfl⟩ := exists_langlands_decomp hW hj hp
  obtain ⟨h, -, h1, hK, hh⟩ := exists_height hW hj
  have hx : x = 0 := by
    have e1 := hh u hu m hm x t ht 1
    have e2 := hK 1 _ hk
    rw [mul_one] at e1
    rw [one_mul] at e2
    rw [e2, h1, add_zero] at e1
    exact e1.symm
  subst hx
  have ht1 : t = 1 := (existsUnique_isSplit hW 0).unique ht isSplit_one
  subst ht1
  rw [mul_one] at hk ⊢
  have hk' : u * m ∈ maxK ε := by rw [← KG_eq]; exact hk
  rw [GlobalTheory.RealIwasawa.eq_one_of_mul_mem_compact hW u hu m hm.1 hk', one_mul]
  exact hm
end GlobalTheory.IndNonzero
