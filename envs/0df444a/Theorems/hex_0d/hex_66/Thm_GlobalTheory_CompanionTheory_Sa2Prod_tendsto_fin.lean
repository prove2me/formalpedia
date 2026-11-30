-- Prove2me | Theorems.hex_0d.hex_66.Thm_GlobalTheory_CompanionTheory_Sa2Prod_tendsto_fin
-- name    : GlobalTheory.CompanionTheory.Sa2Prod.tendsto_fin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:13:14.070134+00:00
-- url     : https://prove2.me/theorems/0d660183-ac59-5dc7-9aae-ed3f6afb91a2
-- title:
--   Sa2 Prod: tendsto fin
-- statement:
--   The Sa2 Prod construction uses the tendsto fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L102-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L102-L138

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.Sa2Prod.tendsto_fin (e : Finset (HeightOneSpectrum (𝓞 F)) → Af F)
    (he1 : ∀ T, ∀ v ∈ T, evalV F v (e T) = 1) (he0 : ∀ T, ∀ v, v ∉ T → evalV F v (e T) = 0) (a : Af F) :
    Tendsto (fun T => e T * a) atTop (nhds a) := by sorry
