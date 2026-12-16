-- Prove2me | Theorems.hex_1b.hex_26.Thm_GlobalTheory_TorCls_Borel_map_ofId_eq
-- name    : GlobalTheory.TorCls.Borel.map_ofId_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:36:51.964876+00:00
-- url     : https://prove2.me/theorems/1b26d859-50c9-525a-975c-8cc1cabcf399
-- title:
--   Borel: map of Id eq
-- statement:
--   The Borel construction uses the map of Id eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BorelFiniteClassNumberCentraliserTorus.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BorelFiniteClassNumberCentraliserTorus.lean#L60-L69

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Definitions.hex_16.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetAwayP
import Definitions.hex_36.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsClosedZeroLocusGL
import Definitions.hex_77.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BorelFiniteClassNumberCentraliserTorus
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_80.hex_ff.Thm_GlobalTheory_TwOrbFin_Bnd_map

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

theorem GlobalTheory.TorCls.Borel.map_ofId_eq {D B : Type} [Ring D] [Algebra ℚ D] [CommRing B] [Algebra ℚ B] (x : ℚ ⊗[ℚ] D) :
    Algebra.TensorProduct.map (Algebra.ofId ℚ B) (AlgHom.id ℚ D) x =
      (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] B ⊗[ℚ] D) (Algebra.TensorProduct.lid ℚ D x) := by sorry
