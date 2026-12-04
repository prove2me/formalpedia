-- Prove2me | Theorems.hex_32.hex_06.Thm_UpperTheory_V_AlgebraTools_jqLine
-- name    : UpperTheory.V.AlgebraTools.jqLine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:54:30.738393+00:00
-- url     : https://prove2.me/theorems/32068c00-c49b-52bc-befd-62b4e745c0b8
-- title:
--   Algebra Tools: jq Line
-- statement:
--   The Algebra Tools construction uses the jq Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwJqLine.lean#L83-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwJqLine.lean#L83-L126

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
import Definitions.hex_14.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqEmbed
import Definitions.hex_b2.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqMult
import Definitions.hex_28.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqInj
import Definitions.hex_00.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqTheta
import Definitions.hex_45.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwThetaEx
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_a0.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHeckePairIwC
import Definitions.hex_07.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqLine
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools GlobalTheory.PRep

theorem UpperTheory.V.AlgebraTools.jqLine :
    GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.BernsteinZelevinskyFiniteness → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (C : Subgroup 𝓀[k]ˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → π.IsIrreducible → FiniteDimensional ℂ (fixd π (iwC k n C)) ∧ Module.finrank ℂ (fixd π (iwC k n C)) ≤ n.factorial ∧ ∀ θ : (Fin n → kˣ) →* (Module.End ℂ (fixd π (iwC k n C)))ˣ, (∀ t, Dom t → (θ t : Module.End ℂ (fixd π (iwC k n C))) = hk π (iwC k n C) (diagT k (Fin n) t)) → ∀ (χ : (Fin n → kˣ) →* ℂˣ) (ψ : Fin n → kˣ →* ℂˣ), Function.Injective ψ → torusChar ψ = χ * ((deltaHalf k fun _ : Fin n => Unit).comp (leviTorus k (Fin n)).toMonoidHom) → Module.finrank ℂ (⨅ t, Module.End.maxGenEigenspace (θ t : Module.End ℂ (fixd π (iwC k n C))) (χ t : ℂ) : Submodule ℂ (fixd π (iwC k n C))) ≤ 1 := by sorry
