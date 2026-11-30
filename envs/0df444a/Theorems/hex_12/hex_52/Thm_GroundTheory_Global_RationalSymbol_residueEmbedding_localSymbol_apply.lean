-- Prove2me | Theorems.hex_12.hex_52.Thm_GroundTheory_Global_RationalSymbol_residueEmbedding_localSymbol_apply
-- name    : GroundTheory.Global.RationalSymbol.residueEmbedding_localSymbol_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:28:29.729572+00:00
-- url     : https://prove2.me/theorems/1252a09c-820c-54c5-807e-a8e6273e6f3c
-- title:
--   Rational Symbol: residue Embedding local Symbol apply
-- statement:
--   The Rational Symbol construction uses the residue Embedding local Symbol apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L116-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L116-L128

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ))
open SemiLocal
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]

theorem GroundTheory.Global.RationalSymbol.residueEmbedding_localSymbol_apply (w : PlacesOver L v) (x : (v.adicCompletion ℚ)ˣ)
    {τ : AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ)}
    (hτ : (τ : TopologicalAbelianization (AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ))) =
        LocalField.localReciprocityLimit (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) x)
    (l : L) :
    residueEmbedding (v.adicCompletion ℚ) (w.1.adicCompletion L)
        (algebraMap L (w.1.adicCompletion L) (localSymbol L v x l)) =
      τ (residueEmbedding (v.adicCompletion ℚ) (w.1.adicCompletion L)
        (algebraMap L (w.1.adicCompletion L) l)) := by sorry
