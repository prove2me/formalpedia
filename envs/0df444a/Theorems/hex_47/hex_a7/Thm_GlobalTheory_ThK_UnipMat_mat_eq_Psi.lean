-- Prove2me | Theorems.hex_47.hex_a7.Thm_GlobalTheory_ThK_UnipMat_mat_eq_Psi
-- name    : GlobalTheory.ThK.UnipMat.mat_eq_Psi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:41:56.256427+00:00
-- url     : https://prove2.me/theorems/47a7b10b-3991-5eba-bdb4-6f86d29bc166
-- title:
--   Unip Mat: mat eq Psi
-- statement:
--   The Unip Mat construction uses the mat eq Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMatrixContinuousCoordinates.lean#L215-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMatrixContinuousCoordinates.lean#L215-L264

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixContinuousCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)

theorem GlobalTheory.ThK.UnipMat.mat_eq_Psi {B : Base F E} {d₁ r s i₀ i₁ : ℕ} {W : Spc F E (d₁ + 2)} {W₁ : Spc F E d₁}
    {H' : Plane E (d₁ + 2) d₁} (hW : W.IsSkew σ B r s) (hA : H'.IsAdapted σ B W W₁ i₀ i₁) (u : UA σ W.J)
    (hu : u ∈ unipS σ W.J H') : mat u = Psi σ W.J H' (coA σ W.J H' u, coC σ W.J H' u) := by sorry
