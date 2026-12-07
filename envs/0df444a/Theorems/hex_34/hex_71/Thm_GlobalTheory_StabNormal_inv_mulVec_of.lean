-- Prove2me | Theorems.hex_34.hex_71.Thm_GlobalTheory_StabNormal_inv_mulVec_of
-- name    : GlobalTheory.StabNormal.inv_mulVec_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:55:57.536823+00:00
-- url     : https://prove2.me/theorems/3471d6c5-70d5-5bcc-907d-37a68c23821a
-- title:
--   Stab Normal: inv mul Vec of
-- statement:
--   The Stab Normal construction uses the inv mul Vec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentNormalizerRational.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentNormalizerRational.lean#L30-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_33.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentNormalizerRational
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
noncomputable section
open GlobalTheory GlobalTheory.StabNormal
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.StabNormal.inv_mulVec_of {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) {v w : Fin n → AE F E}
    (h : mat g *ᵥ v = w) : mat g⁻¹ *ᵥ w = v := by sorry
