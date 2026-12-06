-- Prove2me | Theorems.hex_04.hex_29.Thm_GlobalTheory_LeviSplit_frameStab_succ
-- name    : GlobalTheory.LeviSplit.frameStab_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:06.898285+00:00
-- url     : https://prove2.me/theorems/0429b824-721c-5019-a486-21ff6ae5d4cd
-- title:
--   Levi Split: frame Stab succ
-- statement:
--   The Levi Split construction uses the frame Stab succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneModularCharacter.lean#L264-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneModularCharacter.lean#L264-L287

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_5e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementFirst
import Definitions.hex_d4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneModularCharacter
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.LeviSplit
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.StdPar GlobalTheory.SiegelSet

theorem GlobalTheory.LeviSplit.frameStab_succ {n n₁ r : ℕ} {J : Matrix (Fin n) (Fin n) E} {J₁ : Matrix (Fin n₁) (Fin n₁) E}
    {X' : Matrix (Fin n) (Fin (r + 1)) E} {X : Matrix (Fin n₁) (Fin r) E} {ι : Matrix (Fin n) (Fin n₁) E}
    {L : Matrix (Fin n₁) (Fin n) E} {Λ : Matrix (Fin (r + 1)) (Fin n) E} (hΛ : Λ * X' = 1) (hL : L * ι = 1)
    (hL0 : L *ᵥ (fun i => X' i 0) = 0) (hX : ∀ i j, X' i j.succ = (ι * X) i j) {D : Subgroup (AE F E)ˣ} {t : (AE F E)ˣ}
    (ht : t ∈ D) {g : GAd σ J} {h : GAd σ J₁}
    (hv : (matHom _ σ J g).1 *ᵥ incV F (fun i => X' i 0) = t.1 • incV F fun i => X' i 0)
    (hι : (matHom _ σ J g).1 * incM F ι = incM F ι * (matHom _ σ J₁ h).1) (k : Fin r) :
    g ∈ frameStab σ J (initCols X' k.succ) (D.comap Matrix.GeneralLinearGroup.det) ↔
      h ∈ frameStab σ J₁ (initCols X k) (D.comap Matrix.GeneralLinearGroup.det) := by sorry
