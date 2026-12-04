-- Prove2me | Theorems.hex_36.hex_35.Thm_UpperTheory_V_Ws_X1_absPres
-- name    : UpperTheory.V.Ws.X1.absPres
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:28:43.663793+00:00
-- url     : https://prove2.me/theorems/363504a5-8480-58b6-989a-3f9b548d0cca
-- title:
--   X1: abs Pres
-- statement:
--   The X1 construction uses the abs Pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdjointCoefficients/AbsPres.lean#L27-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdjointCoefficients/AbsPres.lean#L27-L97

import Definitions.hex_34.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_ObWeak
import Definitions.hex_18.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_ContConj
import Definitions.hex_ac.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_Descend
import Definitions.hex_43.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_TanInj
import Definitions.hex_ab.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_ConeTan
import Definitions.hex_81.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_SpDims
import Definitions.hex_5f.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_AdFacts
import Definitions.hex_79.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ObsPres
import Definitions.hex_d2.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointMemSp4
import Definitions.hex_0e.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_AbsPres
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.X1.absPres :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (Φ : Fr O Γ) (l : ℕ) [Fact l.Prime] {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)] (a : O →+* Λ), Φ.Std l a → (∀ v, Φ.Mu v = ∅) → (∀ g ∈ Φ.N, a (Φ.ν g) = 1) → ∀ {Γb : Type} [Group Γb] [TopologicalSpace Γb] [IsTopologicalGroup Γb] [T2Space Γb] (π : Γ →* Γb), Φ.Quo π → ∀ c : PD Φ.ι Γ (ResidueField Λ), Φ.IsRes ((residue Λ).comp a) c → ∀ (R : Type) [CommRing R] [Algebra Λ R] [IsCO Λ R] (P : PD Φ.ι Γ R), Φ.IsDef a c P → ∀ (rb : Γb →* M4 (ResidueField Λ)) (hb : ∀ g, ∃ x, IsGSp x (rb g)), rb.comp π = c.r → Module.Finite (ResidueField Λ) (Fr.coneH2 (Φ.loc π) (adSp rb hb) fun v => bor (c.n v)) → ∃ m : ℕ, HasPres Λ R m (Module.finrank (ResidueField Λ) (Fr.coneH2 (Φ.loc π) (adSp rb hb) fun v => bor (c.n v))) ∧ Module.finrank (ResidueField Λ) (Fr.H1C (Φ.loc π) (adSp rb hb) fun v => bor (c.n v)) + 2 ≤ m + Module.finrank (ResidueField Λ) (Fr.coneH0 (adSp rb hb) fun v => bor (c.n v)) := by sorry
