-- Prove2me | Theorems.hex_23.hex_b1.Thm_GlobalTheory_Honda_EvenType_eig_degree
-- name    : GlobalTheory.Honda.EvenType.eig_degree
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:38:15.495823+00:00
-- url     : https://prove2.me/theorems/23b13fdb-0588-5ab1-a0ce-afc0656b44da
-- title:
--   Even Type: eig degree
-- statement:
--   The Even Type construction uses the eig degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsHondaTypeEvenFrobeniusPowers.lean#L143-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsHondaTypeEvenFrobeniusPowers.lean#L143-L165

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_ac.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogAdditiveModPrimeStatement
import Definitions.hex_3e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrimeStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametricStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowers
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda
open GlobalTheory.Honda.EvenType
open Formalism.L2.Th1.C

theorem GlobalTheory.Honda.EvenType.eig_degree : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (l : ℕ) (f e : K⟦X⟧), IntLog f e → ∀ w : K, CoefLe 1 (Formalism.L2.Th1.C.mulBy f e w) → ∀ h : K⟦X⟧, CoefLe ‖(l : K)‖ (h.subst (Formalism.L2.Th1.C.mulBy f e w) - C w * h) → ∀ n : ℕ, (∀ m < n, ‖coeff m h‖ ≤ ‖(l : K)‖) → ‖coeff n h * (w ^ n - w)‖ ≤ ‖(l : K)‖ := by sorry
