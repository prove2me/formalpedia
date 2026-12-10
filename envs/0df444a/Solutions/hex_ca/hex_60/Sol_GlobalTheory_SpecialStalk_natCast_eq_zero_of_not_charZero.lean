-- Prove2me | solution 1 for GlobalTheory.SpecialStalk.natCast_eq_zero_of_not_charZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T14:18:32.175458+00:00
-- url     : https://prove2.me/submissions/0f2f1531-3f41-460e-9d91-1e52e3846e1c

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_2c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingOfMinimal
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
open GlobalTheory GlobalTheory.SpecialStalk
namespace GlobalTheory.SpecialStalk
theorem _root_.solution {V k : Type} [CommRing V] [IsLocalRing V] [Field k] (φ : V →+* k) {p : ℕ}
    (hp : p.Prime) (hV : (p : V) ∈ maximalIdeal V) (hk : ¬ CharZero k) : (p : k) = 0 := by
  obtain ⟨l, hl⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k l with h | rfl
  · by_cases e : l = p
    · exact e ▸ CharP.cast_eq_zero k l
    · exfalso
      have hc : IsCoprime (l : V) (p : V) := Nat.Coprime.cast ((Nat.coprime_primes h hp).2 e)
      have hu : IsUnit (l : V) := by
        by_contra hn
        obtain ⟨a, b, hab⟩ := hc
        exact (maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).2 (hab ▸ add_mem
          (Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).2 hn)) (Ideal.mul_mem_left _ _ hV)))
      have := (hu.map φ).ne_zero
      rw [map_natCast] at this
      exact this (CharP.cast_eq_zero k l)
  · exact absurd (CharP.charP_to_charZero k) hk
end GlobalTheory.SpecialStalk
