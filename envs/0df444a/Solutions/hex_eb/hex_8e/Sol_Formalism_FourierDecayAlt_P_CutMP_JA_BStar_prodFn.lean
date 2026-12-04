-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.prodFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:43:14.934709+00:00
-- url     : https://prove2.me/submissions/961598b9-9392-442c-a770-382912866f37

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_e0.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_multiplierPair_mul
import Theorems.hex_e1.hex_7f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_multiplierPair_one
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_73.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_mul
import Theorems.hex_e0.hex_da.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_one
import Theorems.hex_3c.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_mul
import Theorems.hex_c5.hex_4d.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_one
import Theorems.hex_2b.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_mul
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution : ∀ (n : ℕ) (f g : Fin n → (DQ P).R),
    (List.ofFn fun l => Matrix.scalar (M.Ty P) ((DQ P).fnP (f l) (g l))).prod =
      Matrix.scalar (M.Ty P) ((DQ P).fnP (∏ l, f l) (∏ l, g l))
  | 0, f, g => by rw [List.ofFn_zero, List.prod_nil, Fin.prod_univ_zero, Fin.prod_univ_zero, multiplierPair_one, map_one]
  | n + 1, f, g => by
    rw [List.ofFn_succ, List.prod_cons, solution n (fun i => f i.succ) (fun i => g i.succ), Fin.prod_univ_succ,
      Fin.prod_univ_succ, ← map_mul, multiplierPair_mul]
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
