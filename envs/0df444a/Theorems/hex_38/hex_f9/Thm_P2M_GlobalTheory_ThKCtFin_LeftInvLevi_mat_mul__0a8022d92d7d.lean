-- Prove2me | Theorems.hex_38.hex_f9.Thm_P2M_GlobalTheory_ThKCtFin_LeftInvLevi_mat_mul__0a8022d92d7d
-- name    : P2M_GlobalTheory_ThKCtFin_LeftInvLevi_mat_mul__0a8022d92d7d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:49:13.937803+00:00
-- url     : https://prove2.me/theorems/38f9561e-ffe4-5bd3-ae91-912616444d43
-- title:
--   P2 M Global Theory Th KCt Fin Left Inv Levi mat mul  0a8022d92d7d: P2 M Global Theory Th KCt Fin Left Inv Levi mat mul  0a8022d92d7d
-- statement:
--   The P2 M Global Theory Th KCt Fin Left Inv Levi mat mul  0a8022d92d7d construction uses the P2 M Global Theory Th KCt Fin Left Inv Levi mat mul  0a8022d92d7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneAutomorphicFunctionTwist.lean#L117-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneAutomorphicFunctionTwist.lean#L117-L117

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_8d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomain
import Definitions.hex_bc.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralStatement
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdaptedStatement
import Definitions.hex_dc.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneAutomorphicFunctionTwist
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
noncomputable section
open GlobalTheory GlobalTheory.ThKCtFin GlobalTheory.ThKCtFin.LeftInvLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}

theorem P2M_GlobalTheory_ThKCtFin_LeftInvLevi_mat_mul__0a8022d92d7d (g k : UA σ W.J) : mat (g * k) = mat g * mat k := by sorry

alias «GlobalTheory».«ThKCtFin».«LeftInvLevi».«mat_mul'» := P2M_GlobalTheory_ThKCtFin_LeftInvLevi_mat_mul__0a8022d92d7d
