-- Prove2me | Theorems.hex_0e.hex_3f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_unitH
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.ubl_unitH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:08:56.050581+00:00
-- url     : https://prove2.me/theorems/0e3fd496-f096-5823-afab-ba9d589cd69d
-- title:
--   S7: ubl unit H
-- statement:
--   The S7 construction uses the ubl unit H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomUBL.lean#L202-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomUBL.lean#L202-L215

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.ubl_unitH (h6 : UBLInvSqrt) {S : Set (Mat k r)} (hSG : S ⊆ GV k r) (v : Mat k r → Fin (2 * r + k + 1) → ℂ)
    (hv : ∀ i, U.IsPolyDeg (r + 1) (fun g => v g i)) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ g ∈ S, c ≤ (herm (Hpk k r) (v g) (v g)).re) (n : ℕ) :
    UBL (fun g => unitH k r (v g)) S n (r + 1) (2 * (r + 1)) := by sorry
