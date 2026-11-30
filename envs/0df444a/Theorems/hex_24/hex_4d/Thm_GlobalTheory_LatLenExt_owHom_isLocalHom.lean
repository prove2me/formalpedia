-- Prove2me | Theorems.hex_24.hex_4d.Thm_GlobalTheory_LatLenExt_owHom_isLocalHom
-- name    : GlobalTheory.LatLenExt.owHom_isLocalHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:26:07.611434+00:00
-- url     : https://prove2.me/theorems/244d4cbb-efd1-5f8c-b8e8-194f21b9d4d8
-- title:
--   Lat Len Ext: ow Hom is Local Hom
-- statement:
--   The Lat Len Ext construction uses the ow Hom is Local Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormalizedLengthLatticeQuotientBaseChangeEq.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormalizedLengthLatticeQuotientBaseChangeEq.lean#L65-L71

import Mathlib
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_85.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedLengthLatticeQuotientBaseChangeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 NumberField IsDedekindDomain Module
noncomputable section
open GlobalTheory GlobalTheory.LatLenExt
open Formalism.L2.Col TensorProduct
variable {K : Type} [Field K] [NumberField K] {O : Type} [CommRing O] [IsDomain O]
  (e : K →+* FractionRing O) (he : ∀ a : 𝓞 K, e (a : K) ∈ (algebraMap O (FractionRing O)).range)
variable [IsDiscreteValuationRing O] (w : HeightOneSpectrum (𝓞 K))
  (hw : ∀ a : 𝓞 K, ∀ z : O, algebraMap O (FractionRing O) z = e (a : K) →
    (a ∈ w.asIdeal ↔ ¬ IsUnit z))

theorem GlobalTheory.LatLenExt.owHom_isLocalHom : IsLocalHom (owHom e he w hw) := by sorry
