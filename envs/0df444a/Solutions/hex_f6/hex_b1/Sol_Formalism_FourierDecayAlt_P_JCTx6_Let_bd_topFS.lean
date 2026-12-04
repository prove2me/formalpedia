-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx6.Let.bd_topFS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:43:24.539511+00:00
-- url     : https://prove2.me/submissions/5696a96c-d31c-4eab-964e-d8f571fc4b58

import Mathlib
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_a6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryU1Plain
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_fd.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_Development
import Definitions.hex_cd.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_DegPderivMul
import Definitions.hex_d5.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_Expand
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_e3.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeBoundInBanachSpace
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_51.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactlySupportedBanachModel
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_ce.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WirtingerIntegrationByParts
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Theorems.hex_6f.hex_46.Thm_Formalism_FourierDecayAlt_P_JCTx6_Let_bd_append
import Theorems.hex_6b.hex_bb.Thm_Formalism_FourierDecayAlt_P_JCTx6_Let_bd_mulC
import Theorems.hex_32.hex_9e.Thm_Formalism_FourierDecayAlt_P_JCTx6_Let_bd_nil
import Theorems.hex_cb.hex_1f.Thm_Formalism_FourierDecayAlt_P_JFxB_Xa_lie
import Theorems.hex_ff.hex_f4.Thm_Formalism_FourierDecayAlt_P_JFxB_Xb_lie
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_99.hex_e4.Thm_PI_UnitaryGroupMassFormula_UsCompose_bd_step
import Theorems.hex_e2.hex_d8.Thm_PI_UnitaryGroupMassFormula_UsCompose_degD
import Theorems.hex_87.hex_d9.Thm_PI_UnitaryGroupMassFormula_UsCompose_degDP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.FourierDecayAlt.P.JCTx6
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
noncomputable section
end
end Formalism.FourierDecayAlt.P.JCTx6
namespace Formalism.FourierDecayAlt.P.JCTx6
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
noncomputable section
end
end Formalism.FourierDecayAlt.P.JCTx6
namespace Formalism.FourierDecayAlt.P.JCTx6.Lev0
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.JCTx6.Lev0
namespace Formalism.FourierDecayAlt.P.JCTx6.Link
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.JCTx6.Link
namespace Formalism.FourierDecayAlt.P.JCTx6.Link2
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section casts
variable {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end casts
end
end Formalism.FourierDecayAlt.P.JCTx6.Link2
open Matrix MvPolynomial
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.JCTx6.Let
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.U Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.UsCompose
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k j ρ : ℕ}
section loc
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end loc
private theorem bd_mono' {κ ℓ κ' ℓ' : ℕ} {L : FS k (j + ρ)} (h : Bd k j ρ κ ℓ L) (hκ : κ ≤ κ')
    (hℓ : ℓ ≤ ℓ') : Bd k j ρ κ' ℓ' L := by
  intro e he
  obtain ⟨h1, h2, h3⟩ := h e he
  exact ⟨h1.trans hκ, h2.trans hℓ, h3⟩
section shapes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end shapes
end Formalism.FourierDecayAlt.P.JCTx6.Let
namespace Formalism.FourierDecayAlt.P.JCTx6.Let
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.U Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.UsCompose
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.JCTx6.Let
namespace Formalism.FourierDecayAlt.P.JCTx6.Let
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.U Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.UsCompose
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k j ρ : ℕ}
section shapes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end shapes
end Formalism.FourierDecayAlt.P.JCTx6.Let
namespace Formalism.FourierDecayAlt.P.JCTx6.Let
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.U Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.UsCompose
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k j ρ : ℕ}
section shapes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end shapes
end Formalism.FourierDecayAlt.P.JCTx6.Let
namespace Formalism.FourierDecayAlt.P.JCTx6.Let
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.U Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.UsCompose
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k j ρ : ℕ}
section shapes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end shapes
end Formalism.FourierDecayAlt.P.JCTx6.Let
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.JCTx6.Int
open Formalism.FourierDecayAlt.P.Dx2.SL
end Formalism.FourierDecayAlt.P.JCTx6.Int
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.JCTx6.Int
open Formalism.FourierDecayAlt.P.Dx2.SL
end Formalism.FourierDecayAlt.P.JCTx6.Int
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.JCTx6.Int
open Formalism.FourierDecayAlt.P.Dx2.SL
end Formalism.FourierDecayAlt.P.JCTx6.Int
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.JCTx6.Int
open Formalism.FourierDecayAlt.P.Dx2.SL
end Formalism.FourierDecayAlt.P.JCTx6.Int
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.JCTx6.Pos
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section loc
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end loc
section cle
variable {F₀ G₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
variable {k r : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
end cle
end Formalism.FourierDecayAlt.P.JCTx6.Pos
open Matrix MeasureTheory Filter Topology Metric
noncomputable section
namespace Formalism.FourierDecayAlt.P.JCTx6.Pos
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
end Formalism.FourierDecayAlt.P.JCTx6.Pos
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.JCTx6.Pos
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
end Formalism.FourierDecayAlt.P.JCTx6.Pos
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.JCTx6.Pos
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
end Formalism.FourierDecayAlt.P.JCTx6.Pos
namespace Formalism.FourierDecayAlt.P.JCTx6.Asm
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
end Formalism.FourierDecayAlt.P.JCTx6.Asm
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end
end
end
end
end
end
end
end
end
end

set_option autoImplicit false
open Matrix MvPolynomial
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx6 Formalism.FourierDecayAlt.P.JCTx6.Let
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.U Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.UsCompose
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.JCTx6.Let
theorem _root_.solution {κ ℓ : ℕ} (u : ℂ) (a b : Fin (2 * (j + ρ) + k + 1)) {L : FS k (j + ρ)}
    (h : Bd k j ρ κ ℓ L) : Bd k j ρ (κ + j) (ℓ + 1) (topFS k j ρ u a b L) := by
  have hP : DegDP := fun N X q => degDP X q
  unfold topFS
  refine bd_append ?_ (bd_append ?_ ?_)
  · split_ifs
    · exact bd_mono' (bd_mulC u h) (Nat.le_add_right _ _) (Nat.le_succ _)
    · exact bd_nil
  · exact bd_step hP degD (JFxB.Xa_lie a b) h
  · exact bd_mulC Complex.I (bd_step hP degD (JFxB.Xb_lie a b) h)
end Formalism.FourierDecayAlt.P.JCTx6.Let
