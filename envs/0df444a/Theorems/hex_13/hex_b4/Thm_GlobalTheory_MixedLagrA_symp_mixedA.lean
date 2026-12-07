-- Prove2me | Theorems.hex_13.hex_b4.Thm_GlobalTheory_MixedLagrA_symp_mixedA
-- name    : GlobalTheory.MixedLagrA.symp_mixedA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:25:05.733678+00:00
-- url     : https://prove2.me/theorems/13b40a9a-3eae-5b24-a15f-6d532d6fb7cb
-- title:
--   Mixed Lagr A: symp mixed A
-- statement:
--   The Mixed Lagr A construction uses the symp mixed A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleSeesaw.lean#L73-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleSeesaw.lean#L73-L107

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionIsPair
import Definitions.hex_8c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicPlaneVanishesAdelicStatement
import Definitions.hex_12.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicEmbeddedVanishesAdelicStatement
import Definitions.hex_62.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlaneStatement
import Definitions.hex_c3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpaceStatement
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_b3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleSeesaw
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
noncomputable section
open GlobalTheory GlobalTheory.MixedLagrA
open Matrix GlobalTheory.MixedLagrX
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}

theorem GlobalTheory.MixedLagrA.symp_mixedA {B : Base F E} {j₀ j₁ i₀ i₁ : ℕ} {H : Plane E n n₁} {H' : Plane E d d₁}
    (hH : H.IsAdapted σ B X X₁ j₀ j₁) (hH' : H'.IsAdapted σ B W W₁ i₀ i₁) (M : Model σ X W) (M₁ : Model σ X₁ W₁)
    {m m' : Matrix (Fin n) (Fin d) (AE F E)} (h : IsMixedA M₁ H H' m) (h' : IsMixedA M₁ H H' m') :
    (M.co.e m).1 ⬝ᵥ (M.co.e m').2 - (M.co.e m').1 ⬝ᵥ (M.co.e m).2 = 0 := by sorry
