-- Prove2me | Theorems.hex_37.hex_8e.Thm_GlobalTheory_T_exists_self_dual_scaled_hermitian_inert
-- name    : GlobalTheory.T.exists_self_dual_scaled_hermitian_inert
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:26:13.98883+00:00
-- url     : https://prove2.me/theorems/378ec2d8-70d5-5352-8623-4993ea12e526
-- title:
--   T: exists self dual scaled hermitian inert
-- statement:
--   The T construction uses the exists self dual scaled hermitian inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualScaledHermitianInertStatement.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualScaledHermitianInertStatement.lean#L15-L19

import Mathlib
import Definitions.hex_96.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualScaledHermitianInert
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_2f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualScaledHermitianInertStatement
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_self_dual_scaled_hermitian_inert : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (d r s : ℕ) (W : Spc F E d), IsCMExt F E σ → Algebra.Unramified (𝓞 F) (𝓞 E) → W.IsSkew σ B r s →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), w.under (𝓞 F) = v → Formalism.UG.IsInertAt F E v w →
    ∃ δ : E, δ ≠ 0 ∧ IsHermND σ (δ • W.J.map σ) ∧ IsSelfDualAt σ (δ • W.J.map σ) W.L v := by sorry
