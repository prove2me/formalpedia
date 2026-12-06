-- Prove2me | Theorems.hex_0d.hex_2e.Thm_GlobalTheory_T_skew_hermitian_real_place_signature_normal
-- name    : GlobalTheory.T.skew_hermitian_real_place_signature_normal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:06:24.573325+00:00
-- url     : https://prove2.me/theorems/0d2e689a-5626-57ba-97ae-440ffee2f7e9
-- title:
--   T: skew hermitian real place signature normal
-- statement:
--   The T construction uses the skew hermitian real place signature normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianRealPlaceSignatureNormalStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianRealPlaceSignatureNormalStatement.lean#L15-L16

import Mathlib
import Definitions.hex_04.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianRealPlaceSignatureNormal
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_91.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianRealPlaceSignatureNormalStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.skew_hermitian_real_place_signature_normal : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d r s : ℕ) (W : Spc F E d), B.IsGood σ → W.IsSkew σ B r s → ∀ c : E, c ≠ 0 → σ c = -c → ∀ w : InfinitePlace F, ∃ (ε : Fin d → Bool) (P : Matrix (Fin d) (Fin d) ℂ), IsUnit P ∧ Pᴴ * (c • W.J.map σ).map (B.emb w).1 * P = Formalism.REAL.Jm ε ∧ (P⁻¹ * W.θ w * P = Formalism.REAL.Jm ε ∨ P⁻¹ * W.θ w * P = -Formalism.REAL.Jm ε) := by sorry
