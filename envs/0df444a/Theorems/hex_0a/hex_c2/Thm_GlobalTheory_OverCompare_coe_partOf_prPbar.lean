-- Prove2me | Theorems.hex_0a.hex_c2.Thm_GlobalTheory_OverCompare_coe_partOf_prPbar
-- name    : GlobalTheory.OverCompare.coe_partOf_prPbar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:05:09.999135+00:00
-- url     : https://prove2.me/theorems/0ac2f9da-e625-5ebc-ba5f-5c3043b5078b
-- title:
--   Over Compare: coe part Of pr Pbar
-- statement:
--   The Over Compare construction uses the coe part Of pr Pbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L568-L572
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L568-L572

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {n : Type}
variable {σ : E →ₐ[F] E}
  {s : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}

theorem GlobalTheory.OverCompare.coe_partOf_prPbar (hs : GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.IsSplitting σ v s)
    (Λ : Submodule (intV E v) (n → E ⊗[F] v.adicCompletion F)) :
    (GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.partOf (GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.prPbar s) Λ : Set (n → v.adicCompletion F)) =
      GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.pr₂ s '' (Λ : Set _) := by sorry
