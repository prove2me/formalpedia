-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.cellJacquet_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:17:44.84091+00:00
-- url     : https://prove2.me/submissions/2af7754e-aa0b-43da-ab7b-e61de3fcccd5

import Mathlib
import Definitions.hex_c4.hex_92.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellGroups
import Definitions.hex_7d.hex_23.Def_GroundTheory_AutomorphicForms_GeometricLemmaCount
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Theorems.hex_17.hex_1b.Thm_GroundTheory_Automorphic_Parabolic_avgOver_eq_zero_of_forall
import Theorems.hex_2f.hex_a3.Thm_GroundTheory_Automorphic_Parabolic_unipotentRadical_le_blockUpper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (levi F n β) W)
variable {Y : Set (GL (Fin n) F)} (hYo : IsOpen Y)
  (hCY : closure (doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ)) ∩ Y = doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ))
include hYo hCY
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {f : parabolicIndSpace F n β σ} (hf : f ∈ supportedIn σ Y)
    (hfC : ∀ g ∈ doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
      (blockUpper F n γ), (f : GL (Fin n) F → W) g = 0)
    {m : GL (Fin n) F} (hm : m ∈ levi F n γ) : cellJacquet γ w σ f m = 0 := by
  obtain ⟨e, he⟩ := exists_cellSupp σ hYo hCY hf hm
  have hK := isCellCompact_unipotentCompactG (F := F) (γ := γ) e
  rw [cellJacquet_eq_cellEv σ hYo hCY hf hm hK he]
  unfold cellEv
  rw [avgOver_eq_zero_of_forall (fun k hk => ?_), map_zero, smul_zero]
  apply hfC
  rw [one_mul]
  exact mem_doubleCoset.2 ⟨1, (blockUpper F n β).one_mem, k * m,
    (blockUpper F n γ).mul_mem (unipotentRadical_le_blockUpper (hK.1 hk)) (levi_le_blockUpper hm),
    by group⟩
end GroundTheory.Automorphic.Parabolic
