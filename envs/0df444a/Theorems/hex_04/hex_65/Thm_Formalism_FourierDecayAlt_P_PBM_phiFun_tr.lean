-- Prove2me | Theorems.hex_04.hex_65.Thm_Formalism_FourierDecayAlt_P_PBM_phiFun_tr
-- name    : Formalism.FourierDecayAlt.P.PBM.phiFun_tr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:53:36.901374+00:00
-- url     : https://prove2.me/theorems/0465422d-a495-5279-bb55-e66f81d38a4e
-- title:
--   PBM: phi Fun tr
-- statement:
--   The PBM construction uses the phi Fun tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VecVAppendSingletonEqVecVSliceAt.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VecVAppendSingletonEqVecVSliceAt.lean#L18-L27

import Definitions.hex_a6.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterInt
import Definitions.hex_41.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactCoefficientAppend
import Definitions.hex_db.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCoefContSupp
import Definitions.hex_bd.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVAppendSingletonEqVecVSliceAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.phiFun_tr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (R j ρ' : ℕ) (hj : j = R) (hρ : ρ' = 0)
    (σ : Equiv.Perm (Fin j)) (d : Fin j → ℂ) (z z' : Fin (2 * R + k + 1) → ℂ) (F : B.Mat k R → E)
    (e1 : R = j + 0 + ρ') (e2 : j + 0 + ρ' = R) (γ : B.Mat k ρ') :
    U.PhiFun (s := 0) k ρ' σ d (D.castV e1 z) (D.castV e1 z') (D.castF e2 F) (fun a => a.elim0) γ =
      U.PhiFun (s := 0) k 0 (hj ▸ σ) (hj ▸ d) z z' F (fun a => a.elim0) (hρ ▸ γ) := by sorry
