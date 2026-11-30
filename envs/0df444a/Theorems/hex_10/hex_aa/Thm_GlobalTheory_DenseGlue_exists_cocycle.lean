-- Prove2me | Theorems.hex_10.hex_aa.Thm_GlobalTheory_DenseGlue_exists_cocycle
-- name    : GlobalTheory.DenseGlue.exists_cocycle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:18:22.58325+00:00
-- url     : https://prove2.me/theorems/10aa3c92-4a73-573f-a27c-6140730d0af6
-- title:
--   Dense Glue: exists cocycle
-- statement:
--   The Dense Glue construction uses the exists cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L305-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L305-L350

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue

theorem GlobalTheory.DenseGlue.exists_cocycle {X P : Scheme.{0}} [IsLocallyNoetherian X] [GlobalTheory.IsNormalScheme X] [IsReduced X] (U : X.Opens)
    [IsDominant U.ι] (p : P ⟶ X) [Smooth p] [GeometricallyIntegral p] {e : X ⟶ P} (he : e ≫ p = 𝟙 X)
    {L₀ : LB P} (h₀ : IsOn (p ⁻¹ᵁ U) L₀) (r₀ : RigD e L₀) {Ix : Type} (V : Ix → X.Opens) (L : Ix → LB P)
    (hL : ∀ i, IsOn (p ⁻¹ᵁ V i) (L i)) (r : ∀ i, RigD e (L i)) (v : ∀ i, Cmp (p ⁻¹ᵁ (V i ⊓ U)) (L i) L₀)
    (hv : ∀ i, IsoOn _ (L i) L₀ (v i)) (hn : ∀ i, PicGlue.Norm e _ (L i) L₀ (v i) (r i) r₀) :
    ∃ w : ∀ i k, Cmp (p ⁻¹ᵁ V i ⊓ p ⁻¹ᵁ V k) (L i) (L k), (∀ i k, IsoOn _ (L i) (L k) (w i k)) ∧
      ∀ (i j k : Ix) (x : P) (a : (L i).ι) (b : (L j).ι) (c : (L k).ι), x ∈ (L i).U a → x ∈ (L j).U b →
        x ∈ (L k).U c → gm (𝟙 P) x _ (w i j a b) * gm (𝟙 P) x _ (w j k b c) = gm (𝟙 P) x _ (w i k a c) := by sorry
