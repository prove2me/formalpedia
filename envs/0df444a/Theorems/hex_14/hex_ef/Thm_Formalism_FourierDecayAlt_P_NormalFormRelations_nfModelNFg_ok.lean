-- Prove2me | Theorems.hex_14.hex_ef.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfModelNFg_ok
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.nfModelNFg_ok
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:09:52.556152+00:00
-- url     : https://prove2.me/theorems/14ef595a-7e72-5b4f-8d08-071ba46b2262
-- title:
--   Normal Form Relations: nf Model NFg ok
-- statement:
--   The Normal Form Relations construction uses the nf Model NFg ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFFinal.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFFinal.lean#L34-L46

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_f4.hex_5c.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_ModelPt
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Definitions.hex_d9.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatBdd
import Definitions.hex_7f.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFModelNFg
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_13.hex_37.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFFinal
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.nfModelNFg_ok (P : M.Par) (L : R.LevelData (MA.A P (MA.DQ P)) P.r) (hP : P.OK)
    (hM : MA.IsModelLevel P (MA.DQ P) L) (l0 : ℕ) (h1 : 1 ≤ l0) (h2 : l0 ≤ P.k) (Y : Finset ℝ) (w : List C.Letter)
    (hw : TBB.AdmW P l0 Y w) (e : Wd.Ix (Fin w.length)) :
    ∃ (m : ℕ) (b : Fin m → MA.A P (MA.DQ P)) (i i' : Fin m → ℕ) (h : Fin m → List (MA.A P (MA.DQ P))),
      (∀ j, b j ∈ Submonoid.closure (MA.bddSet P L)) ∧ (∀ j, i j + i' j = w.length) ∧
      (∀ j, (h j).length = w.length ∧ ∀ a ∈ h j, a ∈ MA.hatSet P L) ∧
      ∑ e' : Wd.Ix (Fin w.length),
          (Fr.ofWord L (MA.startM P (MA.DQ P) l0) (D.positionted w)).F e e' *
            Wd.uw (MA.sites P (MA.DQ P)) (D.positionted w) e' =
        ∑ j, b j * L.Di ^ i j * L.Dbi ^ i' j * (h j).prod := by sorry
