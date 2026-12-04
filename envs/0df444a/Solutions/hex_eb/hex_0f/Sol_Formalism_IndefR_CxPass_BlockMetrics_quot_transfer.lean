-- Prove2me | solution 1 for Formalism.IndefR.CxPass.BlockMetrics.quot_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:11:07.971171+00:00
-- url     : https://prove2.me/submissions/8a159b22-6c56-496a-a5a2-9a4a63808dc6

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_40.hex_7c.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_maj
import Theorems.hex_d0.hex_58.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_HV
import Theorems.hex_3b.hex_d2.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_HV_bot
import Theorems.hex_8c.hex_57.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_adjE
import Theorems.hex_d6.hex_e8.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_transK
import Theorems.hex_a4.hex_8e.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_transC
import Theorems.hex_1f.hex_84.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_metQ
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_19.hex_f2.Thm_Formalism_L2_DIV_BlockDat_HV_pos
import Theorems.hex_53.hex_65.Thm_Formalism_L2_DIV_BlockDat_Pq_surj
import Theorems.hex_74.hex_0b.Thm_Formalism_L2_DIV_BlockDat_XQ_quot
import Theorems.hex_ce.hex_80.Thm_Formalism_L2_DIV_BlockDat_vE_rat
import Theorems.hex_47.hex_37.Thm_Formalism_L2_DIV_gaMat_rat
import Theorems.hex_69.hex_45.Thm_Formalism_L2_DIV_good_at_spec
import Theorems.hex_d0.hex_8d.Thm_Formalism_L2_DIV_map_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution (hq : QuotThrough) (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
    (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (P : Subgroup G) (ψ : P →* Kˣ) (Z : Submodule K B.S.Forms)
    (hZ : ∀ g, Z ≤ Z.comap (B.r g))
    (J : Matrix (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) (Fin (B.dZ ⟨X, P, ψ⟩ Z)) K)
    (hJ : ∀ x, B.toF ⟨X, ⊥, 1⟩ Z (J *ᵥ x) = B.toF ⟨X, P, ψ⟩ Z x) (v : InfinitePlace K) (x y : Fin (B.dZ ⟨X, P, ψ⟩ Z) → K) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, P, ψ⟩ Z) v x y =
      (((Nat.card P : ℝ)⁻¹ : ℝ) : ℂ) * Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, ⊥, 1⟩ Z) v (J *ᵥ x) (J *ᵥ y) := by
  obtain ⟨hDC, hvC, hvE, ⟨NK, hN⟩, hPC, hJi⟩ := blk_transK B hv0 h X hX P ψ Z hZ J hJ
  have key := blk_transC hq v.embedding B.S.H (B.vE ⟨X, ⊥, 1⟩) (B.vE ⟨X, P, ψ⟩) (B.S.gaMat B.r (goodAt X P ψ))
    _ _ (B.HV ⟨X, ⊥, 1⟩) (B.HV ⟨X, P, ψ⟩) (B.Pq ⟨X, ⊥, 1⟩ Z) (B.Pq ⟨X, P, ψ⟩ Z) NK J (Nat.card P) Nat.card_pos
    (blk_HV_bot B X) (blk_HV B X P ψ) (BlockDat.vE_rat (B := B) (ℓ := ⟨X, ⊥, 1⟩) hv0 h hX)
    (BlockDat.vE_rat (B := B) (ℓ := ⟨X, P, ψ⟩) hv0 h hX)
    (gaMat_rat B.S B.r h.actRat (goodAt X P ψ) (good_at_spec K v0 hv0 G X hX P ψ).rat)
    (BlockDat.HV_pos (B := B) (ℓ := ⟨X, ⊥, 1⟩) hv0 h hX v)
    (map_surj _ _ (BlockDat.Pq_surj (B := B) (ℓ := ⟨X, ⊥, 1⟩) (Z := Z) hv0 h hX))
    (map_surj _ _ (BlockDat.Pq_surj (B := B) (ℓ := ⟨X, P, ψ⟩) (Z := Z) hv0 h hX))
    hDC hvC hvE (blk_adjE B hv0 h X hX P ψ) hN hJi hPC
  refine blk_maj (B.XQ ⟨X, P, ψ⟩ Z) (B.XQ ⟨X, ⊥, 1⟩ Z) v J _ ?_ x y
  rw [blk_metQ _ _ _ (BlockDat.XQ_quot (B := B) (ℓ := ⟨X, P, ψ⟩) (Z := Z) hv0 h hX) v,
    blk_metQ _ _ _ (BlockDat.XQ_quot (B := B) (ℓ := ⟨X, ⊥, 1⟩) (Z := Z) hv0 h hX) v, key]
end Formalism.IndefR.CxPass.BlockMetrics
