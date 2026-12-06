-- Prove2me | Theorems.hex_3d.hex_ab.Thm_GlobalTheory_TorFinArch_herm_map_eq
-- name    : GlobalTheory.TorFinArch.herm_map_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:43:11.42401+00:00
-- url     : https://prove2.me/theorems/3dab80ed-4ca8-5a2b-9dda-5f804368abef
-- title:
--   Tor Fin Arch: herm map eq
-- statement:
--   The Tor Fin Arch construction uses the herm map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianNormAdaptedPos.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianNormAdaptedPos.lean#L19-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_e5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesInf
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_1f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNormAdaptedPos
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin GlobalTheory.TorFin
noncomputable section
open GlobalTheory GlobalTheory.TorFinArch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.TorFinArch.herm_map_eq (σ : E →ₐ[F] E) (hτσ : ∀ (τ : E →+* ℂ) (x : E), τ (σ x) = star (τ x)) (hσ : ∀ x, σ (σ x) = x)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (c : E) (p q : Fin n → E) (τ : E →+* ℂ) :
    (star (fun i => τ (p i)) ᵥ* (c • J.map σ).map τ) ⬝ᵥ (fun i => τ (q i)) = τ (c * σ (form σ J p q)) := by sorry
