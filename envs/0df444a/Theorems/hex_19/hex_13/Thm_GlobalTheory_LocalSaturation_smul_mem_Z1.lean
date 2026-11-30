-- Prove2me | Theorems.hex_19.hex_13.Thm_GlobalTheory_LocalSaturation_smul_mem_Z1
-- name    : GlobalTheory.LocalSaturation.smul_mem_Z1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:53:47.49259+00:00
-- url     : https://prove2.me/theorems/1913e1af-aca9-56f2-850d-38fb974b76d9
-- title:
--   Local Saturation: smul mem Z1
-- statement:
--   The Local Saturation construction uses the smul mem Z1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalConditionAboveLSaturatedOfSelmerSetup.lean#L181-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalConditionAboveLSaturatedOfSelmerSetup.lean#L181-L203

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.LocalSaturation
open GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles GlobalTheory.BKIntegralToRational
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O) (P : LocPrime l) {m : ℕ} (T : (Ω ≃ₐ[E] Ω) →* GL (Fin m) O)
variable [IsTopologicalRing O]
variable {Λ : Type} [CommRing Λ] [Algebra O Λ] (κ : (Ω ≃ₐ[E] Ω) →* Λˣ)
  (B : Type) [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B]

theorem GlobalTheory.LocalSaturation.smul_mem_Z1 [IsLocalRing O] (had : IsAdic (IsLocalRing.maximalIdeal O))
    [IsLocalRing Λ] [IsLocalHom (algebraMap O Λ)] (hB : Tors Λ B) (hκ : ∀ g ∈ Gw, κ g = 1)
    {c : ↥Gw → Fin m → O} (hc : c ∈ intCrys Bw P T) (b : B) :
    (fun g j => algebraMap O Λ (c g j) • b) ∈ Z1 ((repOn T κ B).comp Gw.subtype) := by sorry
