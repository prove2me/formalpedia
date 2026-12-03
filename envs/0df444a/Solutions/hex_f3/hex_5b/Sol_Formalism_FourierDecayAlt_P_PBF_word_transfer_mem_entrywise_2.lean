-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBF.word_transfer_mem_entrywise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:50:55.270147+00:00
-- url     : https://prove2.me/submissions/1a5eb50b-ab1e-4ec8-9a9b-a89af22ca330

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_df.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualKernelLemmas
import Definitions.hex_f8.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPositivity
import Theorems.hex_ec.hex_8e.Thm_Formalism_FourierDecayAlt_P5_HerA_entries_mem_mul
import Theorems.hex_92.hex_0a.Thm_Formalism_FourierDecayAlt_P5_HerA_io_mem
import Theorems.hex_83.hex_d2.Thm_Formalism_FourierDecayAlt_P5_HerA_reflection_entries_mem
import Theorems.hex_09.hex_dd.Thm_Formalism_FourierDecayAlt_P5_HerA_reflection_transpose_entries_mem
import Theorems.hex_e6.hex_12.Thm_Formalism_FourierDecayAlt_P5_io_mem
import Theorems.hex_e0.hex_6c.Thm_Formalism_FourierDecayAlt_P_W_entries_mem_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5.HerA
open scoped ComplexConjugate
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S]
variable {𝒜 : StarSubalgebra ℂ A}
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (QQ : ℂ → M2 A) (w : List (Letter ℂ S)) (Y : ℂ) (hQ : ∀ a b, QQ Y a b ∈ 𝒜) :
    E2 𝒜 (TTw QQ w Y) := by
  induction w with
  | nil =>
    intro a b
    show io (QQ Y a b) ∈ entSub 𝒜
    exact io_mem (hQ a b)
  | cons l w ih =>
    by_cases hp : l.plus
    · rw [TTw, if_pos hp]; exact entries_mem_mul ih (reflection_entries_mem _ _)
    · rw [TTw, if_neg hp]; exact entries_mem_mul (reflection_transpose_entries_mem _ _) ih
end Formalism.FourierDecayAlt.P.PBF
