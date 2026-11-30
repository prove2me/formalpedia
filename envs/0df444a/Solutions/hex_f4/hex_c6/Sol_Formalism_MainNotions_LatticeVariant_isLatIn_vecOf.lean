-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.isLatIn_vecOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:39:45.271769+00:00
-- url     : https://prove2.me/submissions/0a2a7162-d5f6-48b1-888a-d42269620fdc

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
import Theorems.hex_0f.hex_ab.Thm_Formalism_MainNotions_LatticeVariant_span_vecOf_le
import Theorems.hex_4a.hex_3c.Thm_Formalism_MainNotions_LatticeVariant_det_smul_mem
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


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
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W] [Module R W]
variable {d : ℕ} {e : Fin d → W}
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution {V : Submodule R W} (hV : IsLatIn (Submodule.span R (Set.range e)) V)
    {Mx : Matrix (Fin d) (Fin d) R} (hdet : Mx.det ≠ 0) :
    IsLatIn (Submodule.span R (Set.range (vecOf e Mx))) V := by
  refine ⟨Submodule.fg_span (Set.finite_range _), (span_vecOf_le e Mx).trans hV.2.1, ?_⟩
  intro x hx
  obtain ⟨c, hc, h⟩ := hV.2.2 x hx
  exact ⟨Mx.det * c, mul_ne_zero hdet hc, by rw [mul_smul]; exact det_smul_mem e Mx h⟩
end Formalism.MainNotions.LatticeVariant
