-- Prove2me | Theorems.hex_42.hex_ea.Thm_UpperTheory_V_Pa_chebOne
-- name    : UpperTheory.V.Pa.chebOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:34:24.505236+00:00
-- url     : https://prove2.me/theorems/42eaaf18-6655-5774-adca-8427a8fa8ce7
-- title:
--   Pa: cheb One
-- statement:
--   The Pa construction uses the cheb One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ChebotarevFamilies/ChebOne.lean#L54-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ChebotarevFamilies/ChebOne.lean#L54-L108

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_1a.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_ChebOne
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.chebOne :
    ∀ (L Ω : Type) [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (U : Subgroup (G L Ω)) (g : G L Ω) (A : Set (Plc (Lp L))), IsOpen (U : Set (G L Ω)) → A.Finite → ∃ (v : Plc (Lp L)) (w : Plc L) (B : ValuationSubring Ω) (σ : G L Ω), v ∉ A ∧ IsPlaceOver B w ∧ IsPlaceOver B v ∧ Dec (F := Lp L) B ≤ (resP L Ω).range ∧ IsFrob (F := L) B (normV w) σ ∧ σ * g⁻¹ ∈ U := by sorry
