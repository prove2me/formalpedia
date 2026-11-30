-- Prove2me | Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
-- name    : GlobalTheory.TorsFrameInt.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:18:34.379339+00:00
-- url     : https://prove2.me/theorems/06ea668a-36da-5c07-8ed5-4d389c10ece2
-- title:
--   Tors Frame Int: core
-- statement:
--   The Tors Frame Int construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionFramePowEqIntegralGenerator.lean#L258-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionFramePowEqIntegralGenerator.lean#L258-L325

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.TorsFrameInt

theorem GlobalTheory.TorsFrameInt.core {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {X H B : Scheme.{0}} {L : LB X} {M : LB H}
    (hL : L.IsLB) (hM : M.IsLB) (p : H ⟶ Sp V) (e : Sp V ⟶ H) (hs : Smooth p) (hg : GeometricallyIntegral p)
    [IsSeparated p] (he : e ≫ p = 𝟙 _) (eK : Sp (FractionRing V) ⟶ pullback p (jK V))
    (h₁ : eK ≫ pullback.fst p (jK V) = jK V ≫ e) (h₂ : eK ≫ pullback.snd p (jK V) = 𝟙 _)
    (eA : B ⟶ X) (t : Sp (FractionRing V) ⟶ B) (ψ : pullback p (jK V) ⟶ X) (h₃ : eK ≫ ψ = t ≫ eA)
    (nG : H ⟶ H) (nK : pullback p (jK V) ⟶ pullback p (jK V)) (nA : X ⟶ X) (hp : nG ≫ p = p)
    (c₁ : nK ≫ ψ = ψ ≫ nA) (c₂ : nK ≫ pullback.fst p (jK V) = pullback.fst p (jK V) ≫ nG) (c₃ : eK ≫ nK = eK)
    (c₄ : e ≫ nG = e)
    (w : LB.Iso (M.pull (pullback.fst p (jK V))) (L.pull ψ)) (hw : w.IsGen)
    (rig : LB.Gen (L.pull eA)) (hrig : rig.IsGen) (rigM : LB.Gen (M.pull e)) (hrigM : rigM.IsGen) (N : ℤ) :
    ∃ l : ((Sp (FractionRing V)).presheaf.stalk (cpt (FractionRing V)))ˣ,
      ∀ (α : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 X, nA] ![N, -1])), α.IsGen →
      ∀ (h : Sp V ⟶ H) (x : Sp (FractionRing V) ⟶ pullback p (jK V)), h ≫ p = 𝟙 _ →
        x ≫ pullback.fst p (jK V) = jK V ≫ h → x ≫ pullback.snd p (jK V) = 𝟙 _ → x ≫ nK = eK →
        ∀ (i : M.ι), ⊤ ≤ h ⁻¹ᵁ M.U i → ∀ J, Good L (cpt (FractionRing V)) J → ∀ τ,
        val α (t ≫ eA) (cpt _) J = val rig t (cpt _) J ^ N * (val rig t (cpt _) J)⁻¹ →
        τ ^ N = val α (x ≫ ψ) (cpt _) J * val rig t (cpt _) J →
        ∃ v ∈ intU V, τ ^ N = (l * gw w x (cpt _) (J (x ≫ ψ)) (fun _ => i)) ^ N * v := by sorry
