-- Prove2me | Theorems.hex_0e.hex_eb.Thm_GlobalTheory_ThK_TorusCentre_pow_shear
-- name    : GlobalTheory.ThK.TorusCentre.pow_shear
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:13:21.506862+00:00
-- url     : https://prove2.me/theorems/0eeb9bcd-8dc7-57a1-939f-f96fae9e629d
-- title:
--   Torus Centre: pow shear
-- statement:
--   The Torus Centre construction uses the pow shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L320-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L320-L327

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
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.ThK.TorusCentre.pow_shear (Q : Matrix (Fin d) (Fin d) R) (X Y : Fin d → R) (β : R) (hx : Q *ᵥ X = X) (hy : Q *ᵥ Y = Y + β • X)
    (N : ℕ) : Q ^ N *ᵥ Y = Y + ((N : R) * β) • X := by sorry
