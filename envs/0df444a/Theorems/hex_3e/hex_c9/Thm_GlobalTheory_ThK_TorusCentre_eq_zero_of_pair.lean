-- Prove2me | Theorems.hex_3e.hex_c9.Thm_GlobalTheory_ThK_TorusCentre_eq_zero_of_pair
-- name    : GlobalTheory.ThK.TorusCentre.eq_zero_of_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T23:07:34.405976+00:00
-- url     : https://prove2.me/theorems/3ec92599-1e34-52bc-b25a-b9a9db889a02
-- title:
--   Torus Centre: eq zero of pair
-- statement:
--   The Torus Centre construction uses the eq zero of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L118-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L118-L131

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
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

theorem GlobalTheory.ThK.TorusCentre.eq_zero_of_pair (hJ : IsUnit J₁.det) (u : Fin d₁ → R) (h : ∀ u' : Fin d₁ → R, (u ᵥ* J₁) ⬝ᵥ (fun i => c (u' i)) = 0) :
    u = 0 := by sorry
