-- Prove2me | solution 1 for Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.hecke_length_bound_localised
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:25:41.562851+00:00
-- url     : https://prove2.me/submissions/8c3dcb00-d510-4671-9b50-b9a5107a9943

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_39.hex_4d.Def_Formalism_CharacterColumnKernels_Assemble
import Definitions.hex_e3.hex_b4.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CongMem
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_a6.hex_23.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IsUnitDetOfConst
import Definitions.hex_5f.hex_87.Def_Formalism_CharacterColumnKernels_StatLowestInZ
import Definitions.hex_10.hex_ba.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelLengthBound
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_c4.hex_21.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SumIteLe
import Definitions.hex_5e.hex_ea.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SplitFibre
import Definitions.hex_8f.hex_81.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SpacedProductLowerBound
import Definitions.hex_04.hex_30.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IdemNormalForm
import Mathlib
import Definitions.hex_15.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SmulEqZeroIffCrit
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Theorems.hex_cd.hex_d0.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_hecke_length_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module IsDiscreteValuationRing Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.TruncatedSeriesCountingIdentities
open Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
namespace Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
theorem _root_.solution {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)
    (Z' : Finset (N.X i)) (hZ' : Z' ⊆ N.Z i) (α : Module.End (N.O i) (N.Mt i)) (A : ℤ) (hA : A ≠ 0)
    (hcomm : ∀ f : N.T i, α * N.act i f = N.act i f * α)
    (h1 : ∀ x ∈ Z', ∀ u ∈ heckeEig (N.T i) (N.act i) x,
      α.baseChange (Formalism.MainNotions.N.KK N i) u = (A : Formalism.MainNotions.N.KK N i) • u)
    (h0 : ∀ x ∈ N.Z i, x ∉ Z' → ∀ u ∈ heckeEig (N.T i) (N.act i) x,
      α.baseChange (Formalism.MainNotions.N.KK N i) u = 0) :
    lenUnit (O := N.O i) (N.l i)
        (↥(Formalism.MainNotions.N.MtUp N i Z') ⧸ (Formalism.MainNotions.N.MtLow N i Z').comap (Formalism.MainNotions.N.MtUp N i Z').subtype) ≤
      ∑ π ∈ Z', (N.mult i π : ℚ) * (N.vcc i π + padicValInt (N.l i) A) := by
  have := N.T_local i
  exact hecke_length_bound (N.T i) (N.act i) (N.l i) (N.T_sep i) (N.Z i) Z' hZ' α A hA hcomm h1 h0
end Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
