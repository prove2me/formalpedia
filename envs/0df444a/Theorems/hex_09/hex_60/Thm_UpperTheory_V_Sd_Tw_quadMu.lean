-- Prove2me | Theorems.hex_09.hex_60.Thm_UpperTheory_V_Sd_Tw_quadMu
-- name    : UpperTheory.V.Sd.Tw.quadMu
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:55:50.552958+00:00
-- url     : https://prove2.me/theorems/0960731e-2dcc-5ed5-a7c8-d0f38086bf18
-- title:
--   Tw: quad Mu
-- statement:
--   The Tw construction uses the quad Mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/TorsionOrderFrobenius/QuadMu.lean#L350-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/TorsionOrderFrobenius/QuadMu.lean#L350-L375

import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
import Definitions.hex_21.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_ExistsQuadraticGaussSum
import Definitions.hex_6b.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_TorsionOrderFrobenius_QuadMu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Base
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Tw

theorem UpperTheory.V.Sd.Tw.quadMu (K Ω : Type) [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Algebra K Ω]
    (hK : Module.finrank ℚ K = 2) (s : G ℚ Ω) (hs : ∀ ζ : Ω, ζ ^ (discr K).natAbs = 1 → s ζ = ζ) : s ∈ galOf ℚ K Ω := by sorry
