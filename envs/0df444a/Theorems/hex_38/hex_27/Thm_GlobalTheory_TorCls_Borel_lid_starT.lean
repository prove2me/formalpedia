-- Prove2me | Theorems.hex_38.hex_27.Thm_GlobalTheory_TorCls_Borel_lid_starT
-- name    : GlobalTheory.TorCls.Borel.lid_starT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:06.384983+00:00
-- url     : https://prove2.me/theorems/38276dd1-dd6a-5224-8142-0ca8750ef20f
-- title:
--   Borel: lid star T
-- statement:
--   The Borel construction uses the lid star T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BorelFiniteClassNumberCentraliserTorus.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BorelFiniteClassNumberCentraliserTorus.lean#L51-L58

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Definitions.hex_16.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetAwayP
import Definitions.hex_36.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsClosedZeroLocusGL
import Definitions.hex_77.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BorelFiniteClassNumberCentraliserTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.LKTrip
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.Borel
variable {N : ℕ} {S : Set (MvPolynomial (Fin N × Fin N) ℚ)} (hS : HeckeCharacterZeroLocus.IsGroupLocus S)

theorem GlobalTheory.TorCls.Borel.lid_starT {D : Type} [Ring D] [Algebra ℚ D] (σ : D →+* Dᵐᵒᵖ) (x : ℚ ⊗[ℚ] D) :
    Algebra.TensorProduct.lid ℚ D (starT σ ℚ x).unop = (σ (Algebra.TensorProduct.lid ℚ D x)).unop := by sorry
