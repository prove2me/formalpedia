-- Prove2me | Theorems.hex_43.hex_34.Thm_GlobalTheory_FibreIdent_Law_swap
-- name    : GlobalTheory.FibreIdent.Law.swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:14:34.17429+00:00
-- url     : https://prove2.me/theorems/4334b98a-6b8e-506e-b7ff-4fac618240bf
-- title:
--   Law: swap
-- statement:
--   The Law construction uses the swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedSpaceTwoBlockIntertwiner.lean#L62-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedSpaceTwoBlockIntertwiner.lean#L62-L86

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_e8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedTwoBlockEquiv
import Definitions.hex_39.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSpaceTwoBlockIntertwiner
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_FinWeil_IsHeis_swap
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_Grow_ModGrowth__swap_882dfb18aec7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FibreIdent
open Filter Topology Matrix
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a a' N : ℕ}

theorem GlobalTheory.FibreIdent.Law.swap {e : Fin a ⊕ Fin a' ≃ Fin N} {e' : Fin a' ⊕ Fin a ≃ Fin N} {α β : kˣ →* ℂˣ} {f : GL (Fin N) k → ℂ}
    (hf : Law e α β f) (w c : GL (Fin N) k)
    (hw : ∀ X : Matrix (Fin N) (Fin N) k, (w.val * X * (w⁻¹).val).submatrix e e =
      (X.submatrix e' e').submatrix Sum.swap Sum.swap) :
    Law e' β⁻¹ α⁻¹ (fun x => f (w * invT x * c)) := by sorry
