-- Prove2me | Theorems.hex_11.hex_cd.Thm_Formalism_FourierDecayAlt_P_exists_compact_cutoff_coefficient
-- name    : Formalism.FourierDecayAlt.P.exists_compact_cutoff_coefficient
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:26:56.854158+00:00
-- url     : https://prove2.me/theorems/11cd54f3-c111-586b-b441-5715f7320aa8
-- title:
--   P: exists compact cutoff coefficient
-- statement:
--   The P construction uses the exists compact cutoff coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsCompactCutoffCoefficient.lean#L251-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsCompactCutoffCoefficient.lean#L251-L275

import Definitions.hex_df.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbHeadTopOf
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_4b.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsCompactCutoffCoefficient
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBI

theorem Formalism.FourierDecayAlt.P.exists_compact_cutoff_coefficient {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq)
    (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (hF : KB.CptCoef p.T.base F) (h : C.LPt) (hh : D.IsLocPt h P.r) :
    ∃ F₁ : B.Mat P.k P.r → (Wq →L[ℂ] Wp), KB.CptCoef p.T.base F₁ ∧
      (∀ w, KB.CutWord P p.l0 w → ∀ (e : Wd.Ix (Fin w.length)) (Cb : ℝ), KB.InDDplus2 P p.l0 p.T.base Cb p.Θ →
        ∀ ζ : ℂ, p.V (p.Θ.Θ w e F) (h ++ [(1, ζ)]) = p.V (p.Θ.Θ w e F₁) (h ++ [(1, ζ)])) ∧
      (∀ (w : List C.Letter) (e : Wd.Ix (Fin w.length)),
        KB.slv p.T F P.r le_rfl w h hh.2 e = KB.slv p.T F₁ P.r le_rfl w h hh.2 e) ∧
      ∃ K : Set ℂ, IsCompact K ∧ (0 : ℂ) ∉ K ∧
        ∀ g, F₁ g ≠ 0 → Dmin P.k P.r p.T.base.z p.T.base.z' g ⟨P.r, by omega⟩ ∈ K := by sorry
