-- Prove2me | Theorems.hex_0b.hex_ac.Thm_GlobalTheory_ThK_TorusCentre_pair_y
-- name    : GlobalTheory.ThK.TorusCentre.pair_y
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:12:09.348637+00:00
-- url     : https://prove2.me/theorems/0bac38e6-b16f-5f65-b6b1-cab134e76345
-- title:
--   Torus Centre: pair y
-- statement:
--   The Torus Centre construction uses the pair y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L104-L108

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {R : Type} [CommRing R] (c : R →+* R) {d d₁ : ℕ} {J : Matrix (Fin d) (Fin d) R} {I : Matrix (Fin d) (Fin d₁) R}
  {J₁ : Matrix (Fin d₁) (Fin d₁) R} {X Y : Fin d → R}

theorem GlobalTheory.ThK.TorusCentre.pair_y (h3y : Iᵀ *ᵥ (J *ᵥ fun i => c (Y i)) = 0) (hxy : X ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 1)
    (hyy : Y ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 0) (u : Fin d₁ → R) (a b : R) :
    (I *ᵥ u + a • X + b • Y) ⬝ᵥ J *ᵥ (fun i => c (Y i)) = a := by sorry
