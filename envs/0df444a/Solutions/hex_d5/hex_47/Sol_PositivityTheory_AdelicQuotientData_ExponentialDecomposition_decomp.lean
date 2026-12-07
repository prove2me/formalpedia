-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.ExponentialDecomposition.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:51:19.480957+00:00
-- url     : https://prove2.me/submissions/6f8b1d2f-adbd-46fc-83c2-757d85b4a3aa

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_27.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ExponentialDecomposition
import Theorems.hex_4e.hex_cf.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_torusPow_zero
import Theorems.hex_e7.hex_ce.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_exp_of_mem
import Theorems.hex_1d.hex_17.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_uu_one
import Theorems.hex_c3.hex_7e.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_uu_mul
import Theorems.hex_42.hex_ca.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_uu_fl
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_dd.hex_2f.Thm_GroundTheory_Automorphic_Iwasawa_exists_eq_mul_torusPow_iwasawaExponent
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.ExponentialDecomposition
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.ExponentialDecomposition
theorem _root_.solution (hG : jumpWindows.G0) {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
    (S T : Finset (Pl E)) : ∀ g : GA E k, (∀ w, w ∉ S → Iwasawa.iwasawaExponent _ k (cLoc w g) = 0) →
      (∀ w, w ∉ S → w ∉ T → cLoc w g ∈ GLnLocal.integralGL (w.adicCompletion E) k) →
      ∃ n g₀ κ : GA E k, UU 0 n ∧ InS S g₀ ∧ cInf κ = 1 ∧ (∀ w ∈ S, cLoc w κ = 1) ∧
        (∀ w, cLoc w κ ∈ GLnLocal.integralGL (w.adicCompletion E) k) ∧ g = n * g₀ * κ := by
  obtain ⟨-, -, -, hloc, hlocne, -, -, -, -, -, hsplit, -⟩ := hG E k
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro g _ hK
    obtain ⟨g₀, h1, h2, h3⟩ := hsplit S g
    refine ⟨1, g₀, g₀⁻¹ * g, uu_one, h3, ?_, ?_, ?_, ?_⟩
    · rw [map_mul, map_inv, h1, inv_mul_cancel]
    · intro w hw
      rw [map_mul, map_inv, h2 w hw, inv_mul_cancel]
    · intro w
      by_cases hw : w ∈ S
      · rw [map_mul, map_inv, h2 w hw, inv_mul_cancel]
        exact one_mem _
      · rw [map_mul, map_inv, h3 w hw, inv_one, one_mul]
        exact hK w hw (Finset.notMem_empty w)
    · group
  | insert v T hvT ih =>
    intro g hexp hK
    by_cases hvS : v ∈ S
    · refine ih g hexp fun w hw hwT => hK w hw fun h => ?_
      rcases Finset.mem_insert.1 h with h | h
      · exact hw (h ▸ hvS)
      · exact hwT h
    · obtain ⟨u, hu, κ, hκ, he⟩ := Iwasawa.exists_eq_mul_torusPow_iwasawaExponent _ k (cLoc v g)
      rw [hexp v hvS, torusPow_zero, mul_one] at he
      have hloc' : ∀ w, w ≠ v → cLoc w ((fl k v u)⁻¹ * g) = cLoc w g := by
        intro w hw
        rw [map_mul, map_inv, hlocne v w u hw, inv_one, one_mul]
      have hv' : cLoc v ((fl k v u)⁻¹ * g) = κ := by
        rw [map_mul, map_inv, hloc v u, he, inv_mul_cancel_left]
      obtain ⟨n, g₀, κ', hn, h1, h2, h3, h4, h5⟩ := ih ((fl k v u)⁻¹ * g)
        (fun w hw => by
          by_cases hwv : w = v
          · subst hwv
            rw [hv']
            exact exp_of_mem _ _ hκ
          · rw [hloc' w hwv]
            exact hexp w hw)
        (fun w hw hwT => by
          by_cases hwv : w = v
          · subst hwv
            rw [hv']
            exact hκ
          · rw [hloc' w hwv]
            exact hK w hw fun h => (Finset.mem_insert.1 h).elim hwv hwT)
      refine ⟨fl k v u * n, g₀, κ', uu_mul (uu_fl v hu) hn, h1, h2, h3, h4, ?_⟩
      rw [mul_assoc, mul_assoc, ← mul_assoc n, ← h5, ← mul_assoc, mul_inv_cancel, one_mul]
end PositivityTheory.AdelicQuotientData.ExponentialDecomposition
