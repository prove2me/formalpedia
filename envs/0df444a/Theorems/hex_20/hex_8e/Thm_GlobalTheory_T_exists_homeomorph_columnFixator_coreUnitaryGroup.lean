-- Prove2me | Theorems.hex_20.hex_8e.Thm_GlobalTheory_T_exists_homeomorph_columnFixator_coreUnitaryGroup
-- name    : GlobalTheory.T.exists_homeomorph_columnFixator_coreUnitaryGroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T19:33:33.196326+00:00
-- url     : https://prove2.me/theorems/208e4a5f-60bf-51e2-bdf0-df6f778a4d78
-- title:
--   T: exists homeomorph column Fixator core Unitary Group
-- statement:
--   The T construction uses the exists homeomorph column Fixator core Unitary Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomeomorphColumnFixatorCoreUnitaryGroupStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomeomorphColumnFixatorCoreUnitaryGroupStatement.lean#L11-L12

import Mathlib
import Definitions.hex_1d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomeomorphColumnFixatorCoreUnitaryGroup
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_3f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomeomorphColumnFixatorCoreUnitaryGroupStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_homeomorph_columnFixator_coreUnitaryGroup : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (j m : ℕ) (C D : Matrix (Fin n) (Fin j) E) (Z : Matrix (Fin n) (Fin m) E) (J₀ : Matrix (Fin m) (Fin m) E), Fr σ J C D Z J₀ → ∃ e : GAd σ J₀ ≃ₜ* (fixG σ J C ⊓ fixG σ J D : Subgroup (GAd σ J)), ∀ g, g ∈ ratPts σ J₀ ↔ (e g : GAd σ J) ∈ ratPts σ J := by sorry
