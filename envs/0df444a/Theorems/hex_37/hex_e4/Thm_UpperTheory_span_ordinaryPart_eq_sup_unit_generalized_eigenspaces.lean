-- Prove2me | Theorems.hex_37.hex_e4.Thm_UpperTheory_span_ordinaryPart_eq_sup_unit_generalized_eigenspaces
-- name    : UpperTheory.span_ordinaryPart_eq_sup_unit_generalized_eigenspaces
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:36:04.977484+00:00
-- url     : https://prove2.me/theorems/37e4008b-859b-46aa-90fa-48c5bc0502d2
-- title:
--   Upper Theory: span ordinary Part eq sup unit generalized eigenspaces
-- statement:
--   The Upper Theory construction uses the span ordinary Part eq sup unit generalized eigenspaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SpanOrdinaryPartEqSupUnitGeneralizedEigenspaces.lean#L31-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SpanOrdinaryPartEqSupUnitGeneralizedEigenspaces.lean#L31-L68

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_c1.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_EigOrdInt
import Definitions.hex_5a.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_AdmLocal
import Definitions.hex_a4.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SpanOrdinaryPartEqSupUnitGeneralizedEigenspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Hi UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite

theorem UpperTheory.span_ordinaryPart_eq_sup_unit_generalized_eigenspaces :
    ∀ (O Ω ι : Type) [CommRing O] [IsCNL O] [Field Ω] [IsAlgClosed Ω] [Algebra O Ω] [Fintype ι] (T₀ : Module.End O (ι → O)) (T : Module.End Ω (ι → Ω)), (∀ v, T (fun i => algebraMap O Ω (v i)) = fun i => algebraMap O Ω (T₀ v i)) → ⨆ μ : {μ : Ω // IsIntUnit O μ}, T.maxGenEigenspace μ.1 = Submodule.span Ω ((fun (v : ι → O) i => algebraMap O Ω (v i)) '' (ordPart T₀ : Set (ι → O))) := by sorry
