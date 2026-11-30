-- Prove2me | Theorems.hex_2c.hex_f1.Thm_Formalism_MainNotions_LatticeVariant_sIdx_spec
-- name    : Formalism.MainNotions.LatticeVariant.sIdx_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:26:35.519909+00:00
-- url     : https://prove2.me/theorems/2cf1161d-bd07-4203-b8f9-fad9057bb42f
-- title:
--   Lattice Variant: s Idx spec
-- statement:
--   The Lattice Variant construction uses the s Idx spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1070-L1091
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1070-L1091

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_c5.hex_70.Thm_Formalism_CyclotomicNorms_PrismSpan_comm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open scoped TensorProduct
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {O Fm : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup Fm] [Module O Fm]
  {B : Submodule O Fm} {d : ℕ} (β : Module.Basis (Fin d) O B)

theorem Formalism.MainNotions.LatticeVariant.sIdx_spec {Λ : Type} [CommRing Λ] [Algebra O Λ] [Module.Flat O Λ]
    {R' : Type} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra O R']
    (hinj : Function.Injective (algebraMap O R')) (l : ℕ) (ev : Λ →ₐ[O] R')
    {w : Fin d → Fm ⊗[O] Λ} (h : ∀ a, IntIn B Λ (w a)) (hdet : ev (mxOf β Λ w).det ≠ 0)
    {V' : Submodule R' (R' ⊗[O] Fm)} (hV : IsLatIn (B.baseChange R') V') :
    LinearIndependent R' (fun a => (TensorProduct.comm O Fm R') (ev.toLinearMap.lTensor Fm (w a))) ∧
    IsLatIn (Submodule.span R'
      (Set.range fun a => (TensorProduct.comm O Fm R') (ev.toLinearMap.lTensor Fm (w a)))) V' ∧
    Formalism.MainNotions.IntegralHeckeForms.sIdx l (B.baseChange R') (Submodule.span R'
      (Set.range fun a => (TensorProduct.comm O Fm R') (ev.toLinearMap.lTensor Fm (w a)))) =
        nval R' l (ev (mxOf β Λ w).det) := by sorry
