-- Prove2me | Theorems.hex_3b.hex_3f.Thm_GlobalTheory_Mass_Levels_mass_levels
-- name    : GlobalTheory.Mass.Levels.mass_levels
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:42:12.556117+00:00
-- url     : https://prove2.me/theorems/3b3ff9f8-c9cc-5a59-97b6-86b1df38ccc0
-- title:
--   Levels: mass levels
-- statement:
--   The Levels construction uses the mass levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasureToRealEqMass.lean#L277-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasureToRealEqMass.lean#L277-L306

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Lev MeasureTheory NumberField Matrix
open Formalism.UG (bc inclE stabAt IsTotDef Jpq)
open Formalism.L2.DIV (UA UQ UR Cl Gam)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Levels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D)))
variable {V K}
variable (V)

theorem GlobalTheory.Mass.Levels.mass_levels (D : D7) (V : HSp D) :
    (∀ K : Subgroup (GL (Fin V.rank) (EAf D)),
      unitaryMass D.sp.cm.sig V.gram (toLev V K) =
        classMass (UQ D.sp.cm V.gram) (K.subgroupOf (UA D.sp.cm V.gram)) ∧
      unitaryMass D.sp.cm.sig V.gram (toLev V K) = classMass (GQ V) (K.comap (finE V)) ∧
      K.comap (finE V) = levA V K ⊔ GinfC V ∧
      clSum V K (fun _ => 1) (fun _ => 1) = (unitaryMass D.sp.cm.sig V.gram (toLev V K) : ℂ) ∧
      (ClassSumOK V K ↔ FiniteClasses (UQ D.sp.cm V.gram) (K.subgroupOf (UA D.sp.cm V.gram))) ∧
      (IsTotDef D.sp.cm.sig V.gram → IsCompact (toLev V K : Set (HA (Af D.host.F) D.sp.cm.sig V.gram)) →
        IsOpen (toLev V K : Set (HA (Af D.host.F) D.sp.cm.sig V.gram)) →
        ClassSumOK V K ∧ 0 < unitaryMass D.sp.cm.sig V.gram (toLev V K) ∧
        ∀ (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), IsMeasLevDef V K μ → IsFundamentalDomain (GQ V) 𝓕 μ →
          (μ 𝓕).toReal = unitaryMass D.sp.cm.sig V.gram (toLev V K))) ∧
    toLev V (latLev V) = latStab V ∧ (levA V (latLev V) : Set (GA D V)) = KsphC V ∅ ∧
    (∀ π : GA D V →* HA (Af D.host.F) D.sp.cm.sig V.gram, IsFinProj D.sp.cm.sig V.gram π →
      ∀ S : Subgroup (HA (Af D.host.F) D.sp.cm.sig V.gram),
        ((GfC V ⊓ S.comap π : Subgroup (GA D V)) : Set (GA D V)) = KsphC V ∅ ↔ S = latStab V) ∧
    IsCompact (latStab V : Set (HA (Af D.host.F) D.sp.cm.sig V.gram)) ∧
    IsOpen (latStab V : Set (HA (Af D.host.F) D.sp.cm.sig V.gram)) ∧
    (IsTotDef D.sp.cm.sig V.gram → ClassSumOK V (latLev V) ∧
      FiniteClasses (ratIn (Af D.host.F) D.sp.cm.sig V.gram) (latStab V) ∧
      0 < unitaryMass D.sp.cm.sig V.gram (latStab V)) := by sorry
