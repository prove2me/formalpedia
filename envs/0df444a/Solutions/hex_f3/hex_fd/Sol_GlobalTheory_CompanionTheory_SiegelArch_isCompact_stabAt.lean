-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelArch.isCompact_stabAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:48:18.933468+00:00
-- url     : https://prove2.me/submissions/3c847423-848f-483c-a89f-eb38e9cd2b6a

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_8b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdaptedMajorant
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqDiagonalOfUpperTriangularOfUnitary
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_CompanionTheory_SiegelArch_isCompact_stabFn
import Theorems.hex_c4.hex_80.Thm_GlobalTheory_CompanionTheory_SiegelArch_arch_unitary
import Theorems.hex_6b.hex_95.Thm_GlobalTheory_CompanionTheory_SiegelArch_exists_lift
import Theorems.hex_38.hex_02.Thm_Formalism_FourierDecayAlt_P_A5x2_exists_lift
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_d7.hex_7b.Thm_GlobalTheory_Orb_isEmbedding_archMat
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelArch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} {w : InfinitePlace F}
namespace GlobalTheory.CompanionTheory.SiegelArch
theorem _root_.solution (hcm : IsCMExt F E σ) (hdet : J.det ≠ 0) (τ : EmbOver E w)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosDef) : IsCompact (stabAt σ J τ P : Set (GArch σ J w)) := by
  have hemb := GlobalTheory.Orb.isEmbedding_archMat J hcm τ
  rw [hemb.isInducing.isCompact_iff]
  have hc : Continuous fun U : Fin n → Fin n → ℂ => (Matrix.of U : Matrix (Fin n) (Fin n) ℂ) := continuous_id
  have hcl : IsClosed {M : Fin n → Fin n → ℂ | (Matrix.of M)ᴴ * J.map τ.1 * Matrix.of M = J.map τ.1} :=
    isClosed_eq ((hc.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hc) continuous_const
  have himg : (fun y i j => archMat σ J τ y i j) '' (stabAt σ J τ P : Set (GArch σ J w)) =
      {M : Fin n → Fin n → ℂ | (Matrix.of M)ᴴ * P * Matrix.of M = P} ∩
        {M : Fin n → Fin n → ℂ | (Matrix.of M)ᴴ * J.map τ.1 * Matrix.of M = J.map τ.1} := by
    ext M
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, arch_unitary J hcm τ y⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy⟩ := exists_lift J hcm hdet τ (m := Matrix.of M) h2
      refine ⟨y, ?_, ?_⟩
      · change (archMat σ J τ y)ᴴ * P * archMat σ J τ y = P
        rw [hy]
        exact h1
      · funext i j
        exact congrFun (congrFun hy i) j
  refine himg ▸ (isCompact_stabFn hP).inter_right hcl
end GlobalTheory.CompanionTheory.SiegelArch
