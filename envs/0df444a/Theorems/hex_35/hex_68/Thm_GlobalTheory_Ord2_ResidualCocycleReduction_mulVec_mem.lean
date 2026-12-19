-- Prove2me | Theorems.hex_35.hex_68.Thm_GlobalTheory_Ord2_ResidualCocycleReduction_mulVec_mem
-- name    : GlobalTheory.Ord2.ResidualCocycleReduction.mulVec_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:09:04.352817+00:00
-- url     : https://prove2.me/theorems/3568c612-f6a5-52ec-aba1-91aee2406bd6
-- title:
--   Residual Cocycle Reduction: mul Vec mem
-- statement:
--   The Residual Cocycle Reduction construction uses the mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducedSelmerCochainMemContinuousCocyclesOfCont.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducedSelmerCochainMemContinuousCocyclesOfCont.lean#L25-L28

import Mathlib
import Definitions.hex_12.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResPlaneSmulEqZero
import Definitions.hex_eb.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaloisRepLocallyConstantModPrimePowStatement
import Definitions.hex_ef.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedSelmerCochainMemContinuousCocyclesOfCont
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ee.hex_96.Thm_Formalism_HermitianLattices_Ext_L3_HU_mulVec_mem
import Theorems.hex_b6.hex_d4.Thm_GlobalTheory_AdelicUnimod_mulVec_mem
import Theorems.hex_c9.hex_a2.Thm_GlobalTheory_UnitarySwap_mulVec_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.ResidualCocycleReduction
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.ResidualCocycleReduction.mulVec_mem (c : Coef l) (M : Matrix (Fin 2) (Fin 2) (Qbar l)) (v : Fin 2 → Qbar l)
    (hM : ∀ i j, M i j ∈ c.O) (hv : ∀ j, v j ∈ c.O) (i : Fin 2) : (M *ᵥ v) i ∈ c.O := by sorry
