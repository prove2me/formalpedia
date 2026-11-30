-- Prove2me | solution 1 for GlobalTheory.Mem.FinOrder.finite_order_of_inf_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:30:31.625055+00:00
-- url     : https://prove2.me/submissions/2f4d8723-f88a-4990-be29-fcf0103535fb

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_b8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevelStatement
import Definitions.hex_0d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharFiniteOrderOfTrivialAtInfinity
import Theorems.hex_00.hex_f9.Thm_GlobalTheory_Mem_FinOrder_exists_pow_congr
import Theorems.hex_77.hex_4e.Thm_GlobalTheory_Mem_FinOrder_triv_inf
import Theorems.hex_37.hex_8a.Thm_GlobalTheory_Mem_FinOrder_exists_decomp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_94.hex_f6.Thm_GlobalTheory_Mem_Chr_finPartI_mem_unitIdl
import Theorems.hex_ad.hex_71.Thm_GlobalTheory_Mem_LocTriv_eq_one_of_local
import Theorems.hex_59.hex_6c.Thm_GlobalTheory_Mem_UnitIndex_finiteIndex_unitIdl_sup
import Theorems.hex_58.hex_ba.Thm_GlobalTheory_T_heckeCharacter_unramified_ae_and_exists_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FinOrder
variable {L : Type} [Field L] [NumberField L]
open Classical
namespace GlobalTheory.Mem.FinOrder
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (χ : HChar L),
    (∀ k, χ.inf k = 1) → ∃ n : ℕ, 0 < n ∧ χ.OrderDvd n := by
  intro L _ _ χ h
  obtain ⟨hfin, hlev⟩ := GlobalTheory.T.heckeCharacter_unramified_ae_and_exists_level L χ
  have hm : ∀ v, ∃ m : ℕ, 0 < m ∧ ∀ x, IsUnitAt v x → χ.loc v x ^ m = 1 := by
    intro v
    obtain ⟨n, hn⟩ := hlev v
    obtain ⟨m, hm, hx⟩ := exists_pow_congr v n
    refine ⟨m, hm, fun x hu => ?_⟩
    rw [← map_pow]
    refine hn _ ?_ (hx x hu)
    show Valued.v (((x ^ m : (v.adicCompletion L)ˣ) : v.adicCompletion L)) = 1
    rw [Units.val_pow_eq_pow_val, map_pow, show Valued.v (x : v.adicCompletion L) = 1 from hu, one_pow]
  choose m hm0 hm using hm
  set M := ∏ v ∈ hfin.toFinset, m v with hM
  have hM0 : 0 < M := Finset.prod_pos fun v _ => hm0 v
  have hloc : ∀ v x, IsUnitAt v x → χ.loc v x ^ M = 1 := by
    intro v x hx
    by_cases hv : χ.UnrAt v
    · rw [hv x hx, one_pow]
    · obtain ⟨d, hd⟩ : m v ∣ M := Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.2 hv)
      rw [hd, pow_mul, hm v x hx, one_pow]
  have hunit : ∀ a ∈ unitIdl L, (χ ^ M).1 a = 1 := by
    intro a ha
    obtain ⟨u, hu⟩ := exists_decomp a
    have h1 : (χ ^ M).1 (finPartI L a) = 1 := by
      refine GlobalTheory.Mem.LocTriv.eq_one_of_local L _ (χ ^ M).2.1 _ (finPartI_mem_unitIdl.2 ha) (fun _ => rfl) fun v x hx => ?_
      refine hloc v x ?_
      show Valued.v (x : v.adicCompletion L) = 1
      rw [hx]
      exact ha v
    have h2 : (χ ^ M).1 (∏ w, infIdele L w (u w)) = 1 := by
      show χ.1 _ ^ M = 1
      rw [triv_inf χ h, one_pow]
    rw [hu, map_mul, h1, h2, one_mul]
  have hle : unitIdl L ⊔ (diagUnits L).range ≤ (χ ^ M).1.ker := by
    refine sup_le hunit ?_
    rintro _ ⟨k, rfl⟩
    exact (χ ^ M).2.2 k
  have hfi := GlobalTheory.Mem.UnitIndex.finiteIndex_unitIdl_sup L
  refine ⟨M * (unitIdl L ⊔ (diagUnits L).range).index, Nat.mul_pos hM0 (Nat.pos_of_ne_zero hfi.index_ne_zero), ?_⟩
  unfold HChar.OrderDvd
  rw [pow_mul]
  refine Subtype.ext (MonoidHom.ext fun a => ?_)
  show (χ ^ M).1 a ^ _ = 1
  rw [← map_pow]
  exact hle (Subgroup.pow_index_mem _ a)
end GlobalTheory.Mem.FinOrder
