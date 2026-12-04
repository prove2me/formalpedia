-- Prove2me | solution 1 for GlobalTheory.UnrKill.unr_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:50:57.45452+00:00
-- url     : https://prove2.me/submissions/9335e3bf-3e56-4d4c-b140-97eaa55e1dcc

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_ac.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedInertKillsUnits
import Theorems.hex_81.hex_ad.Thm_GlobalTheory_UnrKill_exists_prime_mem
import Theorems.hex_eb.hex_ea.Thm_GlobalTheory_UnrKill_vl_eq_zero_of_zeroAt
import Theorems.hex_f3.hex_58.Thm_Formalism_HC_D7_exists_prime_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a5.hex_4f.Thm_GlobalTheory_Mem_Col2_SplitChar_finIdl_fst
import Theorems.hex_ad.hex_71.Thm_GlobalTheory_Mem_LocTriv_eq_one_of_local
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory.Mem.Col2.SplitChar
open GlobalTheory GlobalTheory.UnrKill
namespace GlobalTheory.UnrKill
theorem _root_.solution : ∀ (D : D7) (χ : Formalism.L2.Host.HChar D.host.E), (∀ P : HeightOneSpectrum (𝓞 D.host.E), (∃ q : ℕ, q.Prime ∧ InertQ D q ∧ ((q : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal) → χ.UnrAt P) → ∀ u : (AE D)ˣ, IntU D u → (∀ q : ℕ, q.Prime → ¬ InertQ D q → ZeroAt D q ((u : AE D) - 1)) → χ.1 (GlobalTheory.Mem.Col2.SplitChar.finIdl D u) = 1 := by
  intro D χ hχ u hu hz
  refine GlobalTheory.Mem.LocTriv.eq_one_of_local D.host.E χ.1 χ.2.1 (finIdl D u) (finIdl_unit hu)
    (fun w => by rw [finIdl_fst]; rfl) ?_
  intro P x hx
  obtain ⟨q, hq, hqP⟩ := exists_prime_mem P
  by_cases hI : InertQ D q
  · have hunr := hχ P ⟨q, hq, hI, hqP⟩
    refine hunr x ?_
    show Valued.v (x : P.adicCompletion D.host.E) = 1
    rw [hx]
    exact finIdl_unit hu P
  · have h0 := vl_eq_zero_of_zeroAt (hz q hq hI) (v := P) hqP
    rw [← vl_sub_one, map_eq_zero, sub_eq_zero, ← hx] at h0
    have hx1 : x = 1 := Units.ext h0
    rw [hx1, map_one]
    exact map_one _
end GlobalTheory.UnrKill
